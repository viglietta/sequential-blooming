import Blooming.BitMachinePiece
import Blooming.UniformSign

namespace Bloom.Search.Binary.Turn

theorem sign_access : SignAccess := by
  intro X w l x h t
  obtain ⟨s⟩ := h.service t
  exact (Can.service s).change (fun _ => decide_eq_true_iff)

end Bloom.Search.Binary.Turn
