import NR15.Tier.McTwin
import NR15.Tier.MdPrice
import NR15.Tier.GhEach
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Transmit
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset NR15.Log NR15.Ruler NR15.Handoff
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k m l b r d : ℕ} [NeZero n]
  {i j : Fin n} {x y : Fin n → F} {f g : Mem F}
  {A B G K D V₁ V₂ : Matrix (Fin n) (Fin n) F}
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {z : Ledger F} {op : Sparse.Diagonal F} {X Y : Grid F}

variable {P : Type} {a : ι → P} {u v : ι → Grid F}
  {p q : ι → Log.Book F} {y : ι → Ledger F} {o : ι → Sparse.Diagonal F}
  {r₀ d₀ b₀ c₀ k₀ : ι → ℕ} {j₀ : ι → Grid F × Grid F}


theorem pay_mirror (t : Budget T) (pm : Paid F a r₀ T) (pd : Paid F a d₀ T)
    (px : Paid F a u T) (c : ∀ i, Area (r₀ i) (d₀ i) (T i)) :
    Paid F a (fun i => mirror (r₀ i) (d₀ i) (u i)) T := by
  let S := (ℕ × ℕ) × Grid F
  have e : Fixed F (fun y : (S × ℕ) × ℕ => y.1.1.2 y.2 y.1.2) := by wireStep
  have w := Fixed.var (X:=S) (F:=F)
  exact ((pm.pair pd).pair px).seq
    (w.fst.fst.payRect w.fst.snd e _ t (fun i => ⟨(c i).m₀,(c i).d₀,(c i).pair⟩))

def charge (n d h w l : ℕ) : ℝ :=
  (n:ℝ) * d + n * (h*(l:ℝ)+1) + d * (w*(l:ℝ)+1) + 1

omit [NeZero n] in
theorem fees {t : ℝ} (e : charge n d r b l ≤ t) :
    Area n d t ∧ (n:ℝ) * (r*(l:ℝ)+1) ≤ t ∧ (d:ℝ)*(b*(l:ℝ)+1) ≤ t := by
  dsimp only [charge] at e
  have q : 0 ≤ (d:ℝ)*b*l := by positivity
  have p : 0 ≤ (n:ℝ)*r*l := by positivity
  have a : 0 ≤ (n:ℝ)*d := by positivity
  have s : 0 ≤ (n:ℝ) := by positivity
  have u : 0 ≤ (d:ℝ) := by positivity
  exact ⟨⟨by linarith,by linarith,by linarith⟩,by linarith,by linarith⟩

theorem pay_revise (t : Budget T) (pn : Paid F a r₀ T) (pd : Paid F a d₀ T)
    (po : Paid F a o T) (py : Paid F a y T) (px : Paid F a j₀ T)
    (h : ∀ i, Review.Sizes (b₀ i * k₀ i) (c₀ i * k₀ i) (y i))
    (b : ∀ i, charge (r₀ i) (d₀ i) (c₀ i) (b₀ i) (k₀ i) ≤ T i) :
    Paid F a (fun i => revise (d₀ i) (r₀ i) (o i) (y i) (j₀ i)) T := by
  have e := fun i => fees (b i)
  have c := fun i => (e i).1
  have s := fun i => (c i).swap
  have g := pay_pass t pn pd po py.fst.snd py.snd.snd px.snd c
    (fun i => ⟨(h i).oldRows,(h i).newRows⟩) (fun i => (e i).2.1)
  have v := pay_pass t pd pn po py.fst.fst py.snd.fst (pay_mirror t pd pn g s) s
    (fun i => ⟨(h i).old,(h i).new⟩) (fun i => (e i).2.2)
  exact v.pair (pay_mirror t pn pd v c)

end NR15.Transmit
