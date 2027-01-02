import NR15.Flag.ChamberStage
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Chamber
open NR53 NR53.Phys NR53.Front NR53.Phys.Bands Finset Module NR15.Run
open NR15.Root NR15.Tier NR15.Flag.Ordered NR15.Flag.Numerical
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N m n k t K M r h J S L : ℕ} {U : Type}
    {x : Cabinet F} {Y : Publication F N (Fin m)}
    {τ : Reprice.Task U N} {f : Fin m → U} {pay : Fin m → ℤ}
    {s : Fin N → ℤ} {uid : Fin N → ℕ} {E : Pullback F N}
    {A : Matrix (Fin N) (Fin N) F} {alt : NR53.Skew.Alt A}
    {p : Level.Sound N x} {q : Fold.Slot x} {δ : ℝ}

variable {a b : Cell F N m} {c d : Bool} {G : Grid F}
    {i : Fin N} {j : ℕ} {v : Fin N → F}
    {Ψ : ℕ → Dual F (Fin N → F)}

open Station.Menu
variable {l : ℕ} {e : Station.Stroke F N} {P : Page F} {W : Torch.Page F}
  {ξ : Mem ℕ} {T : Finset (Fin N)}
local notation "here₀" => (node x E a)
local notation "next₀" => (node x E b)
local notation "ids₀" => (Mix.applyIds ξ (Torch.seats W))
local notation "tests₀" => (Torch.audience q d)
local notation "arms₀" => (Zone.arms K (Ridge.rank p q))

variable {I : Type} {T₀ : I → ℝ}

def ok (δ t : ℝ) (v : Request F × Grid F) :=
  (↑(Torch.seats v.1.1.2.1).1:ℝ) ≤ t ∧ Sample.successful δ t (docket v.1,v.2)

theorem paid_docket {X : I → Request F} (v : Budget T₀)
    (s : ∀ i, (↑(Torch.seats (X i).1.2.1).1:ℝ) ≤ T₀ i) :
    Paid F X (docket ∘ X) T₀ := by
  have p := (Fixed.var (F:=F)).paid X v
  have u : Fixed F (fun z : Request F => Torch.seats z.1.2.1) := by circuit
  have k := (p.fst.snd.snd.pair (u.paid X v)).seq (Mix.paid_reindex v s)
  exact p.fst.fst.pair ((k.pair p.snd.fst).pair p.snd.snd)

theorem paid_apply {X : I → Request F × Grid F} (z : 0 < δ)
    (v : Budget T₀) (w : ∀ i, ok δ (T₀ i) (X i)) :
    Paid F X (applyStage ∘ X) T₀ := by
  have p := (Fixed.var (F:=F)).paid X v
  have e := p.fst.seq (paid_docket v (fun i => (w i).1))
  exact (e.pair p.snd).seq (Sample.paid_run z v (fun i => (w i).2))

end NR15.Flag.Aux.Chamber
