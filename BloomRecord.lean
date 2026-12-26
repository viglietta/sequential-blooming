import Blooming.Target

namespace Bloom.Target

open Complexity Search
noncomputable section

structure Record where
  n : Nat
  packet : Packet n
  vertices : List PointQ

def Record.word (x : Record) := code x.packet x.vertices

def Drawing.record {n : Nat} (x : Drawing n) : Record := ⟨n,x.packet,x.vertices⟩

@[simp] theorem Drawing.record_word {n : Nat} (x : Drawing n) : x.record.word = x.word := rfl

end
end Bloom.Target
