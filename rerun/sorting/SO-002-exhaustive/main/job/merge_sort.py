"""A bottom-up merge sort over one array and one buffer."""


def merge_sort(items, key, variant="main"):
    items, buffer, width = list(items), list(items), 1
    while width < len(items):
        for low in range(0, len(items), 2 * width):
            mid, high = min(low + width, len(items)), min(low + 2 * width, len(items))
            left, right = low, mid
            for slot in range(low, high):
                if variant == "loses" and (left == mid or right == high):
                    break
                take_left = left < mid and (
                    right == high
                    or (key(items[left]) < key(items[right]))
                    or (key(items[left]) == key(items[right]) and variant != "unstable")
                )
                if take_left:
                    buffer[slot], left = items[left], left + 1
                else:
                    buffer[slot], right = items[right], right + 1
        items, buffer, width = buffer, items, 2 * width
    return items
