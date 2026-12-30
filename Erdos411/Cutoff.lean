import Erdos411.Search

namespace Erdos411.Search

/-- All terminal blocks are included when the right endpoint is zero. -/
theorem five : clear 0 0 3 3 2 5 = true := by decide +kernel

private theorem block0 : clear 0 5 4 3 2 5 = true := by decide +kernel
private theorem block5 : clear 5 15 4 3 2 5 = true := by decide +kernel
private theorem block15 : clear 15 32 4 3 2 5 = true := by decide +kernel
private theorem block32 : clear 32 55 4 3 2 5 = true := by decide +kernel
private theorem block55 : clear 55 90 4 3 2 5 = true := by decide +kernel
private theorem block90 : clear 90 160 4 3 2 5 = true := by decide +kernel
private theorem block160 : clear 160 320 4 3 2 5 = true := by decide +kernel
private theorem block320 : clear 320 720 4 3 2 5 = true := by decide +kernel
private theorem block720 : clear 720 1600 4 3 2 5 = true := by decide +kernel
private theorem block1600 : clear 1600 3000 4 3 2 5 = true := by decide +kernel
private theorem block3000 : clear 3000 5600 4 3 2 5 = true := by decide +kernel
private theorem block5600 : clear 5600 8200 4 3 2 5 = true := by decide +kernel
private theorem block8200 : clear 8200 10800 4 3 2 5 = true := by decide +kernel
private theorem block10800 : clear 10800 13400 4 3 2 5 = true := by decide +kernel
private theorem block13400 : clear 13400 16000 4 3 2 5 = true := by decide +kernel
private theorem block16000 : clear 16000 18600 4 3 2 5 = true := by decide +kernel
private theorem block18600 : clear 18600 21200 4 3 2 5 = true := by decide +kernel
private theorem block21200 : clear 21200 23800 4 3 2 5 = true := by decide +kernel
private theorem block23800 : clear 23800 26400 4 3 2 5 = true := by decide +kernel
private theorem block26400 : clear 26400 29000 4 3 2 5 = true := by decide +kernel
private theorem block29000 : clear 29000 31600 4 3 2 5 = true := by decide +kernel
private theorem block31600 : clear 31600 34200 4 3 2 5 = true := by decide +kernel
private theorem block34200 : clear 34200 0 4 3 2 5 = true := by decide +kernel

theorem six (t : ℕ) : ∃ lo hi, lo ≤ t ∧ (t < hi ∨ hi = 0) ∧ clear lo hi 4 3 2 5 = true := by
  by_cases h5 : t < 5
  · exact ⟨0, 5, by omega, Or.inl h5, block0⟩
  by_cases h15 : t < 15
  · exact ⟨5, 15, by omega, Or.inl h15, block5⟩
  by_cases h32 : t < 32
  · exact ⟨15, 32, by omega, Or.inl h32, block15⟩
  by_cases h55 : t < 55
  · exact ⟨32, 55, by omega, Or.inl h55, block32⟩
  by_cases h90 : t < 90
  · exact ⟨55, 90, by omega, Or.inl h90, block55⟩
  by_cases h160 : t < 160
  · exact ⟨90, 160, by omega, Or.inl h160, block90⟩
  by_cases h320 : t < 320
  · exact ⟨160, 320, by omega, Or.inl h320, block160⟩
  by_cases h720 : t < 720
  · exact ⟨320, 720, by omega, Or.inl h720, block320⟩
  by_cases h1600 : t < 1600
  · exact ⟨720, 1600, by omega, Or.inl h1600, block720⟩
  by_cases h3000 : t < 3000
  · exact ⟨1600, 3000, by omega, Or.inl h3000, block1600⟩
  by_cases h5600 : t < 5600
  · exact ⟨3000, 5600, by omega, Or.inl h5600, block3000⟩
  by_cases h8200 : t < 8200
  · exact ⟨5600, 8200, by omega, Or.inl h8200, block5600⟩
  by_cases h10800 : t < 10800
  · exact ⟨8200, 10800, by omega, Or.inl h10800, block8200⟩
  by_cases h13400 : t < 13400
  · exact ⟨10800, 13400, by omega, Or.inl h13400, block10800⟩
  by_cases h16000 : t < 16000
  · exact ⟨13400, 16000, by omega, Or.inl h16000, block13400⟩
  by_cases h18600 : t < 18600
  · exact ⟨16000, 18600, by omega, Or.inl h18600, block16000⟩
  by_cases h21200 : t < 21200
  · exact ⟨18600, 21200, by omega, Or.inl h21200, block18600⟩
  by_cases h23800 : t < 23800
  · exact ⟨21200, 23800, by omega, Or.inl h23800, block21200⟩
  by_cases h26400 : t < 26400
  · exact ⟨23800, 26400, by omega, Or.inl h26400, block23800⟩
  by_cases h29000 : t < 29000
  · exact ⟨26400, 29000, by omega, Or.inl h29000, block26400⟩
  by_cases h31600 : t < 31600
  · exact ⟨29000, 31600, by omega, Or.inl h31600, block29000⟩
  by_cases h34200 : t < 34200
  · exact ⟨31600, 34200, by omega, Or.inl h34200, block31600⟩
  exact ⟨34200, 0, by omega, Or.inr rfl, block34200⟩

end Erdos411.Search
