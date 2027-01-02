import NR15.Root.Rescale
import NR15.Run.Compile

/-! Translation of a numerical ordered-star result to the masks of
the public root procedure. The label reader need only realize the
chosen arms. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Port
open NR53 NR53.Branched NR53.Skew NR53.Wedge NR53.Substitute.Pool
open NR15.Root.Board NR15.Digit Finset Tags
open scoped symmDiff
variable {F J : Type} [Field F] [DecidableEq F] [Fintype J] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {o u : ∀ i,Y i} {rank : ∀ i,Y i → ℕ}
  {n r p G : ℕ} {S T : Selection r} {m : Fin n → Fin n}
  {g : ↥S → Fin n} {f : Fin n → Prop} {d sid : Mem ℕ} {live : Mem Bool}
  {id : Plain (Fin n) Y → ℕ} {y : Answer}

def leftMask (r : ℕ) (live : Mem Bool) (d sid : Mem ℕ) (y : Answer) :=
  tab false r (fun i => live i && y.2.2 (sid (d i)))

def lift (r : ℕ) (live : Mem Bool) (d sid : Mem ℕ) (y : Answer) (mask : Mem Bool) :
    Root.Output := (y.1,mask,leftMask r live d sid y)

theorem pending_iff (h : Pins f m g d) (i : ↥S) :
    m (g i) ∈ Units.pending m g T ↔ i.val ∈ T := by
  have p : m (g i) ∈ axes m g ∅ := member.mpr ⟨i,notMem_empty _,rfl⟩
  rw [Units.pending,mem_sdiff,and_iff_right p,member]
  constructor
  · intro q
    by_contra u
    exact q ⟨i,u,rfl⟩
  rintro q ⟨j,y,b⟩
  exact y ((h.inject b).symm ▸ q)

theorem Returns.left (z : Returns id o u (axes m g ∅) (Units.pending m g T) y.1 y)
    (h : Pins f m g d) (b : NR53.Substitute.Pool.chosen r live = S) (c : T ⊆ S)
    (s : ∀ i : ↥S, sid (m (g i)).val = id (.inl (.inl (m (g i))))) :
    NR53.Substitute.Pool.chosen r (leftMask r live d sid y) = T := by
  ext i
  rw [chosen_iff,leftMask,tab_in _ _ i.isLt,Bool.and_eq_true,← chosen_iff,b]
  by_cases m₀ : i ∈ S
  · let l : ↥S := ⟨i,m₀⟩
    have p : m (g l) ∈ axes m g ∅ := member.mpr ⟨l,notMem_empty _,rfl⟩
    rw [and_iff_right m₀,show d i.val = _ from h.slot l,s l,z.live _ p]
    exact pending_iff h l
  exact iff_of_false (fun a => m₀ a.1) (fun t => m₀ (c t))

abbrev Task := (ℕ × Mem Bool × Mem ℕ × Mem ℕ) × Answer × Mem Bool
def task (x : Task) := lift x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2

theorem paid {ι : Type*} (x : ι → Task) {T : ι → ℝ} (b : Budget T)
    (h : ∀ i, ((x i).1.1:ℝ) ≤ T i) :
    Paid F x (fun i => task (x i)) T := by
  let p := fun z : Task × ℕ =>
    z.1.1.2.1 z.2 && z.1.2.1.2.2 (z.1.1.2.2.2 (z.1.1.2.2.1 z.2))
  have u := Paid.input (F:=F) (a:=x) (T:=T)
  exact u.snd.fst.fst.pair (u.snd.snd.pair
    (Fixed.left.fst.payTab (.bit false) (show Fixed F p by unfold p; circuit) x b h))

end NR15.Root.Port
