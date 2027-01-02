import NR15.Flag.Epoch
import NR15.Flag.ZoneRange
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Epoch
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR53.Skew.Hubs
open NR53.Branched NR53.Branched.Rescan.Period Finset
open NR15.Flag.Ordered NR15.Flag.Ordered.Bottom.Pass.Harbor
open NR15.Tier NR15.Tier.Market NR15.Digit
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {c k : ℕ} {δ : ℝ}
    {d e : Market.Desk F} {K K' : Grid F}



open NR15.Trace
abbrev Codes := ℕ × Mem ℕ

def codes (p : Size) (d : Market.Desk F) : Codes :=
  (total p,Study.scatter 0 d.t.pairs (realaddr d) (fun i => i+1))

def raw (b : Codes) (i : ℕ) := if b.2 i = 0 then 2*b.1+i else b.2 i-1

def name (p : Size) (d : Market.Desk F) (i : Fin d.n) := raw (codes p d) i.val

variable {p : Size} {a : Change d e}
    {ι : Type} {T : ι → ℝ}

theorem name_at (p : Size) (d : Market.Desk F) (j : Chart.Axis d.t.pairs) :
    name p d (sideOn d j) = Study.order j := by
  simp [name,raw,codes,imprint]

theorem named (p : Size) (d : Market.Desk F) (i : Fin d.n) :
    (∃ j, i = sideOn d j) ∨ name p d i = 2*total p + i.val := by
  by_cases h : ∃ j, i = sideOn d j
  · exact .inl h
  right
  have q : (codes p d).2 i.val = 0 := by
    apply Market.plant_miss
    intro l e _ u
    obtain ⟨j,b,rfl⟩ := Market.unpack l e
    rw [show 2*j.val+leg b = Study.order (j,b) from rfl,at_leg d] at u
    exact h ⟨_,Fin.ext u.symm⟩
  rw [name,raw,q,if_pos rfl]
  rfl

theorem order_le (w : d.t.pairs ≤ total p) (u : Chart.Axis d.t.pairs) :
    Study.order u < 2*total p := by
  have a := u.1.isLt
  unfold Study.order leg
  split <;> omega

theorem name_low (v : Point c p d K) (i : Fin d.n) : name p d i < 3*total p := by
  rcases named p d i with ⟨j,rfl⟩|h
  · rw [name_at]
    have := order_le v.pairs j
    omega
  rw [h]
  have := v.dims
  omega

theorem name_injective (v : Point c p d K) : Function.Injective (name p d) := by
  intro i j e
  rcases named p d i with ⟨u,rfl⟩|a <;> rcases named p d j with ⟨w,rfl⟩|b
  · rw [name_at,name_at] at e
    have y := congrArg (Study.index (realaddr d)) e
    rw [at_leg,at_leg] at y
    exact Fin.ext y
  · rw [name_at,b] at e
    have := order_le v.pairs u
    omega
  · rw [name_at,a] at e
    have := order_le v.pairs w
    omega
  rw [a,b] at e
  exact Fin.ext (Nat.add_left_cancel e)

theorem Change.Valid.raw_eq (v : a.Valid) (p : Size)
    {i : Fin d.n} (h : a.saved i) (r : ∃ j, i = sideOn d j) :
    name p e (a.σ i) = name p d i := by
  obtain ⟨⟨j,b⟩,rfl⟩ := r
  obtain ⟨l,t,w⟩ := v.serial _ _ h
  change a.σ (sideOn d (j,b)) = sideOn e (l,b) at w
  rw [w,name_at,name_at]
  simp [Study.order,t]

theorem paid_raw (q : ι → Size) (y : ι → Market.Desk F)
    (b : Budget T) (g : ∀ i, Room (y i) (T i)) :
    Paid F (fun i => (q i,basic (y i))) (fun i => codes (q i) (y i)) T := by
  have n : Fixed F (fun x : Size × Market.Request F => 2*x.2.1.pairs) := by circuit
  have h : Fixed F (fun z : (Size × Market.Request F) × ℕ =>
      Study.index z.1.2.2.1.2.2.2.2 z.2) := by circuit
  have o : Fixed F (fun z : (Size × Market.Request F) × ℕ => z.2+1) := by circuit
  exact ((show Fixed F (fun z : Size × Market.Request F => z.1.1) by circuit).paid _ b).pair
    (Market.pay_plant (.num 0) n (.bit true) h o _ b (fun i => (g i).pairs))
end NR15.Flag.Aux.Epoch

