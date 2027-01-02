import NR53.TieLabOuterPass
import NR53.TieLabFeedFront

/-! Read the signed pair costs from the two known leg prices of the initial basis. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval Period Period.Bound
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {u N M k : ℕ} {δ P R C : ℝ}
  {b d : Board F}
  {X : Snapshot x.1.rows x.1.pairs x.2.1}
  {T₀ : I → ℝ} {Q₀ : I → ℕ}

def recoverFees (p : ℕ) (z : Renew.Feed.Thin F) : Mem ℤ :=
  let a := z.2.2.2
  let price := z.2.2.1.2
  tab 0 p fun i =>
    let j := a.1 i
    let w := price j + price (a.2.1 j)
    (if z.1.1 i then 0-w else w) / 2

theorem recovered_fee {a : Settings} {z : State F} {h : ℕ}
    {A : Mat F a.1.1 a.1.2} {w : Fin a.1.2 → ℤ} {L : Prices a.1.1 h}
    (g : Current a A w L z) (i : Fin a.1.2) :
    recoverFees a.1.2 (Renew.Feed.thin z) i.val = w i := by
  obtain ⟨n,τ,C,s,_,f,_,_⟩ := g.full.shared
  have hfee := f.cost.pair i
  have b := f.mask.pair i
  simp only [recoverFees,Renew.Feed.thin,tab_in _ _ i.isLt]
  rw [f.names.other,f.names.tip,hfee,pairFee]
  simp only [b]
  split <;> omega

theorem paid_fees (m : I → ℕ) (z : I → Renew.Feed.Thin F)
    (b : Budget T₀) (h : ∀ i, (m i:ℝ) ≤ T₀ i) :
    Paid F (fun i => (m i,z i)) (fun i => recoverFees (m i) (z i)) T₀ := by
  let Y := ℕ × Renew.Feed.Thin F
  have u := Fixed.var (F:=F) (X:=Y)
  have q := Fixed.var (F:=F) (X:=Y × ℕ)
  have v := q.fst.snd
  have a := v.snd.snd.snd
  have p := v.snd.snd.fst.snd
  have j := a.fst.get q.snd
  have w := (p.get j).plus (p.get (a.snd.fst.get j))
  have t := (v.fst.fst.get q.snd).branch ((Fixed.int 0).minus w) w
  exact u.fst.payTab (.int 0) t.half _ b h

/-! Each real row belongs to a selected pair, or to one of the two slots of a live unit. -/
section
open Matrix Front
variable {r p h n : ℕ} {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r h}
  {J : Selection p} {S : Selection r} {z : State F}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {D : Matrix (Fin n) (Fin n) F} {π : Fin n → ℤ}
  {y : Tableau F} {v : Addr} {l : Ordinary.Answer}

theorem placed_rows {s : Fin n → Bool}
    (e : ∀ i : Fin p, ∀ β : Bool, s (τ.place (.inl i,β)) = true → i ∈ J) :
    Fintype.card {i // s i = true} ≤ 2*J.card + 2*S.card := by
  let pairs := J.disjSum (univ : Finset ↥S)
  let a := pairs ×ˢ (univ : Finset Bool)
  have key (i : Fin n) (g : s i = true) : τ.place.symm i ∈ a := by
    obtain ⟨⟨j,b⟩,rfl⟩ := τ.place.surjective i
    rw [Equiv.symm_apply_apply]
    refine mem_product.mpr ⟨?_,mem_univ _⟩
    cases j with
    | inl x => simpa [pairs] using e x b g
    | inr x => simp [pairs]
  let f : {i // s i = true} → ↥a := fun i => ⟨_,key i i.property⟩
  have t : Function.Injective f := fun i j h =>
    Subtype.ext (τ.place.symm.injective (congrArg Subtype.val h))
  have w := Fintype.card_le_of_injective f t
  rw [Fintype.card_coe] at w
  exact w.trans (by simp [a,pairs]; omega)

/-! Derive the physical height bound directly from a valid oriented tableau. -/
theorem table_rows {a : ℕ} (e : Holds A w L J S (layout τ) a v l y)
    (o : Restart.Oriented J v y) (sync : InSync (layout τ) D π y) :
    a ≤ 2*J.card + 2*S.card := by
  obtain ⟨_,s,_,f,b⟩ := e.form
  rw [← b]
  apply placed_rows (τ:=τ)
  intro i β t
  apply (o i).mp
  rw [e.names.tip,f.color]
  have q := sync.pair i
  rw [← sync.axes] at q
  simp only [shades,signs,f.color] at q
  change s ((layout τ).leg (i,β)) = true at t
  cases β
  · exact t
  simp [t] at q
  exact q

theorem limit_height
    (q : Branched.Full A w L J S z.1 z.2.1 z.2.2)
    (o : Restart.Oriented J z.2.1.2.2 z.2.1.2.1) (g : Completed A J S) :
    height z ≤ 2*r := by
  obtain ⟨_,_,_,_,_,f,_,t⟩ := q.shared
  exact (table_rows f o t).trans (by have := g.2; omega)

end

end NR53.Branched.Rescan.Outer
