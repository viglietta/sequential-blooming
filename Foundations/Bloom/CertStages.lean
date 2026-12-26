import Bloom.CertHints

namespace Bloom.Cert.Ref.Sweep

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

private theorem stage00_ok : stage00.all Hint.check = true := by decide +kernel
private theorem stage01_ok : stage01.all Hint.check = true := by decide +kernel
private theorem stage02_ok : stage02.all Hint.check = true := by decide +kernel
private theorem stage03_ok : stage03.all Hint.check = true := by decide +kernel
private theorem stage04_ok : stage04.all Hint.check = true := by decide +kernel
private theorem stage05_ok : stage05.all Hint.check = true := by decide +kernel
private theorem stage06_ok : stage06.all Hint.check = true := by decide +kernel
private theorem stage07_ok : stage07.all Hint.check = true := by decide +kernel
private theorem stage08_ok : stage08.all Hint.check = true := by decide +kernel
private theorem stage09_ok : stage09.all Hint.check = true := by decide +kernel
private theorem stage10_ok : stage10.all Hint.check = true := by decide +kernel
private theorem stage11_ok : stage11.all Hint.check = true := by decide +kernel
private theorem stage12_ok : stage12.all Hint.check = true := by decide +kernel
private theorem stage13_ok : stage13.all Hint.check = true := by decide +kernel

theorem passed : hints.all Hint.check = true := by
  simp only [hints, List.all_append, stage00_ok, stage01_ok, stage02_ok, stage03_ok, stage04_ok,
    stage05_ok, stage06_ok, stage07_ok, stage08_ok, stage09_ok,
    stage10_ok, stage11_ok, stage12_ok, stage13_ok, Bool.and_self]

end Bloom.Cert.Ref.Sweep
