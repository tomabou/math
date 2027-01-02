import NR15.Mast.Stature
import NR15.Shoal.Plain
import NR15.Root.HighMeasure
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bar

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Repair.Actual.Forest NR53.Repair.Actual.Middle NR53.Branched
open NR53.Branched.Rescan.Renew
open NR53.Wedge NR53.Wedge.Spin NR53.Phase NR53.Substitute.Pool
open NR15.Slope NR15.Meter NR15.Descent Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r p h d o k j₀ t b H N R W : ℕ}
  {A : Mat F r p} {c w : Fin p → ℤ} {J : Selection p} {S : Selection r} {L : Prices r h}
  {τ ν : Reprice.Task (Ordinary.Name p S) n} {a : Layout p S n}
  {v : Addr} {l : Ordinary.Answer} {z : Cabinet F} {x : Tableau F}
  {old newer m : Mem Bool} {labels : Mem ℕ} {y : Panel F} {u : Bank.Old F n}
  {K C D G : Matrix (Fin n) (Fin n) F} {M B : (Fin n → F) →ₗ[F] (Fin n → F)}
  {i j : Fin n} {P : Mouth.Scale} {s : Raise.Batch F} {X : Meter.Source F n}
variable [NeZero n]
variable {out : Raise.Done F} {z' : Cabinet F} {u' : Bank.Old F n}
  {α : Spin.Structure (Fin n)} {q : Fin n → ℤ}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ν₀ : Reprice.Task (Ordinary.Name p S) n}
  {V : Grid F}
open NR53.Phys.Uncut NR53.Phys.Uncut.Timeline.Track
variable {solver : Sparse.Input F → Sparse.Stage F}
open NR53.Branched.Reduce NR53.Branched.Reduce.Peel NR53.Branched.Rescan.Period
open NR53.Phys.Bands NR53.Phys.Reader.Collect
open NR53.Postorder NR53.Postorder.Split NR53.Postorder.Split.Pages
variable {d₀ : ℕ} {a₀ : Fin n → Fin n} {Z : Mem Bool} {b₁ : Bank.New F n}

open NR53.Skew NR53.Skew.Hubs NR53.Branched.Restart

def hubs (y : Roots a₀ (currentPin n z) (shade n z)
    (evalAt n z.1.1.1.2) (piles n z) K M) :
    Hubs (localFamily (Middle.silent F n) (currentPin n z) 0) (Main (currentPin n z)) where
  ofAxis i := ⟨_,y.fixed i⟩
  hub := Subtype.val
  tip := Subtype.val
  own i := Subtype.ext i.property
  diff i := Ne.symm i.property
  cover i := by
    by_cases c : currentPin n z i = i
    · exact .inl c.symm
    exact .inr ⟨⟨i,c⟩,rfl⟩
  exists_tip i := by
    obtain ⟨_,w⟩ := y.shelves _ i.property
    obtain ⟨k,e,h⟩ := w.other
    exact ⟨⟨k,fun a => h (a.symm.trans e)⟩,Subtype.ext e⟩
  direction _ := rfl

theorem upper (p : Bands.Ordered n z) (y : Roots a₀ (currentPin n z) (shade n z)
    (evalAt n z.1.1.1.2) (piles n z) K M) (b : Level.count z ≤ n) : Bands.upper n z := by
  let R := hubs y
  let γ := side (small n z.1.1.1.1.1.2)
  have e : univ.filter (fun i => γ i = true) = small n z.1.1.1.1.1.2 := by
    ext i; simp [γ,Hubs.side]
  have eq (i : Fin n) : {j | currentPin n z j = currentPin n z i} =
      {j | R.ofAxis j = R.ofAxis i} :=
    Set.ext fun _ => ⟨fun x => Subtype.ext x,fun x => congrArg Subtype.val x⟩
  have g : Bands.Forest R (piles n z) γ := by
    intro k
    have m := p k.val
    rw [eq k.val] at m
    change Bands.Tree γ _ _ (R.hub (R.ofAxis (R.hub k))) at m
    rw [show k.val = R.hub k from rfl,R.own] at m
    exact m
  have r := Bands.bound g
  rw [e,small_card (show z.1.1.1.1.1.2 ≤ n from b)] at r
  refine ⟨_,r,?_⟩
  intro i T j v m
  refine Bands.in_keys.mpr ⟨T,⟨m,R.ofAxis i,?_⟩,rfl⟩
  rw [eq i] at v
  exact v

theorem scaled (p : Level.Sound n z) (v : ∀ i : Fin n, TrueDepth (piles n z i))
    (e : P = Root.High.weight N R (Level.count z) h)
    (w : Meter.tall P H (Ridge.deck n z)) :
    Flag.Aux.tall N R h H n z := by
  subst P
  intro i
  simpa only [Nat.mul_one] using (Root.High.count_bound (L:=1) p v (le_refl h) i).trans (w i)

theorem height (e : (Repair.printed z).1.1 = n) (p₀ : Proper n z)
    (b₀ : Level.count z ≤ n) (p : Bands.Ordered n z) (y : Roots a₀ (currentPin n z) (shade n z)
      (evalAt n z.1.1.1.2) (piles n z) K M)
    (v₀ : Separate (Set.range (Branched.layout τ).leg) (currentPin n z) (piles n z))
    (k₀ : P = Root.High.weight N R (Level.count z) h)
    (w : Meter.tall P H (Ridge.deck n z)) (b : 0 < N)
    (c₀ : ∀ i : Fin n, Z i.val = true ↔ i.val < Level.count z) :
    Stature n (Bands.colors n Z) (2*(h+1)) H (slips z) := by
  obtain ⟨P₀,t⟩ := y.shelfFamily
  have sound : Level.Sound n z := ⟨e,b₀,p₀,p,upper p y b₀⟩
  have tall := scaled sound y.valid k₀ w
  have shown := Middle.shown e p₀
  exact collect_caps (T:=P₀) y.valid v₀.closed v₀.flat y.fixed shown (fun _ l => t _ l.2)
    (fun k l => Mast.cap sound c₀ b (t k l.2) (fun i _ => y.valid i)
      (Mast.base shown k) (fun i _ => Mast.top_level tall i))




end NR15.Bar
