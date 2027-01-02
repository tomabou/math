import NR15.Tier.XaTrace
import NR15.Tier.WiRecode
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Watch
open NR53 NR53.Repair NR53.Phys Finset Front Wedge Skew Skew.Hubs
open NR53.Branched.Rescan.Period
variable {F U H : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {P₀ : H → FamilyOut F (Fin n)}
  {d P Q : Fin n → ℤ} {t u α a b : ℤ} {K M D : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} [DecidableEq F] {z z' : Cabinet F}
variable {V : Type} [Fintype V] {s i j : Fin n} {color : Fin n → Bool}
  {times : V → ℤ} {f : V → Fin n → F}
  {h g v : Pile F} {k l r : ℕ}

open NR53.Phys.Uncut NR15.Small.Screen.Archive
variable {c : Front.Data F}

theorem recoded (r : Rise h g 0) (p : ℕ) (d : h.2.1 = g.2.1) (e : h.1 = g.1)
    (s : Save h g h.2.1) : Retained h g p p 0 := by
  have z : Repair.length h = Repair.length g := by
    change h.1 + bottom h h.2.1 = g.1 + bottom g g.2.1
    rw [s.level,d,e]
  refine ⟨r,?_⟩
  intro k t j _
  have w := j.range
  have eq : ∀ l ≤ h.2.1, bottom h l = bottom g l :=
    fun l e => Save.level ⟨by omega,fun u b => s.cores u (b.trans_le e)⟩
  refine ⟨⟨j.base,by omega,by rw [← eq _ w];exact j.lo,?_⟩,?_⟩
  · have u := j.hi
    rw [roof,← d] 
    rw [roof,z] at u
    split
    next b => rwa [ite_eq_left b] at u
    next b => rw [← eq _ (by omega)];rwa [ite_eq_right b] at u
  rw [savedName,savedName,← d]
  split
  · rfl
  next b => exact congrArg (fun (c : ℕ × ℕ × F) => c.2.1) (s.cores k (by omega))

theorem traced_thin (h : Pile F) (p : ℕ) : Retained (thinPile h) h p p 0 :=
  recoded (thin_start h) p rfl rfl ⟨le_rfl,fun _ _ => rfl⟩

theorem traced_canon (h : Pile F) (p : ℕ) : Retained h (canon c h) p p 0 := by
  refine recoded (canon_end h) p rfl rfl ⟨le_rfl,?_⟩
  intro t w
  simp only [core,canon,tab_in _ _ w,fill]

end NR15.Watch
