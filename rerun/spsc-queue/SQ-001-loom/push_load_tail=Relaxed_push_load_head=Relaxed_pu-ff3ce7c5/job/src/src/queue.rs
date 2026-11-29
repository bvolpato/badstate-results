//! A queue for one producer and one consumer on a ring of slots.
//!
//! Each memory ordering is a field, so that one binary can run every choice.

use loom::cell::UnsafeCell;
use loom::sync::atomic::{AtomicUsize, Ordering};

#[derive(Clone, Copy)]
pub struct Orders {
    pub push_load_tail: Ordering,
    pub push_load_head: Ordering,
    pub push_store_tail: Ordering,
    pub pop_load_head: Ordering,
    pub pop_load_tail: Ordering,
    pub pop_store_head: Ordering,
}

pub struct Queue {
    slots: Vec<UnsafeCell<usize>>,
    /// Items that the producer published.
    tail: AtomicUsize,
    /// Slots that the consumer freed.
    head: AtomicUsize,
    orders: Orders,
}

// One thread calls `push` and one thread calls `pop`. The orderings must protect the slots.
unsafe impl Sync for Queue {}
unsafe impl Send for Queue {}

impl Queue {
    pub fn new(capacity: usize, orders: Orders) -> Self {
        Self {
            slots: (0..capacity).map(|_| UnsafeCell::new(0)).collect(),
            tail: AtomicUsize::new(0),
            head: AtomicUsize::new(0),
            orders,
        }
    }

    /// Add an item. Return false if the queue is full.
    pub fn push(&self, item: usize) -> bool {
        let tail = self.tail.load(self.orders.push_load_tail);
        let head = self.head.load(self.orders.push_load_head);
        if tail - head == self.slots.len() {
            return false;
        }
        self.slots[tail % self.slots.len()].with_mut(|slot| unsafe { *slot = item });
        self.tail.store(tail + 1, self.orders.push_store_tail);
        true
    }

    /// Remove the oldest item. Return `None` if the queue is empty.
    pub fn pop(&self) -> Option<usize> {
        let head = self.head.load(self.orders.pop_load_head);
        let tail = self.tail.load(self.orders.pop_load_tail);
        if head == tail {
            return None;
        }
        let item = self.slots[head % self.slots.len()].with(|slot| unsafe { *slot });
        self.head.store(head + 1, self.orders.pop_store_head);
        Some(item)
    }
}
