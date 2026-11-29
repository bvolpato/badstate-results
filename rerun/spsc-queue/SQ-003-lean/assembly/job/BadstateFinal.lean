import Spsc.Spec
import Spsc.IndexesAreSafe
import Spsc.SlotsDoNotCollide
import Spsc.NoOverwrite
import Spsc.SlotsHoldItems
import Spsc.Received
import Spsc.Fifo
import Spsc.Controls

theorem BadstateFinal.indexesAreSafe : Spsc.IndexesAreSafe := Spsc.indexesAreSafe
theorem BadstateFinal.slotsDoNotCollide : Spsc.SlotsDoNotCollide := Spsc.slotsDoNotCollide
theorem BadstateFinal.noOverwrite : Spsc.NoOverwrite := Spsc.noOverwrite BadstateFinal.indexesAreSafe BadstateFinal.slotsDoNotCollide
theorem BadstateFinal.slotsHoldItems : Spsc.SlotsHoldItems := Spsc.slotsHoldItems BadstateFinal.indexesAreSafe BadstateFinal.slotsDoNotCollide
theorem BadstateFinal.received : Spsc.Received := Spsc.received BadstateFinal.indexesAreSafe BadstateFinal.slotsHoldItems
theorem BadstateFinal.fifo : Spsc.Fifo := Spsc.fifo BadstateFinal.received
theorem BadstateFinal.offByOneIsCaught : Spsc.OffByOneIsCaught := Spsc.offByOneIsCaught
