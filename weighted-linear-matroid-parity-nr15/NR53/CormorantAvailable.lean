import NR53.HoopoeProgram
import NR53.ExtractReady
import NR53.TierDistance
import NR53.ExtractGain
import NR53.ExtractUnits
import NR53.ExtractFit

/-! Parameters available before the ordinary call. The descendant tests see the updated physical store, including the root slot. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Extract
open Matrix Finset Skew Skew.Fan Wedge Ordinary Force Rack
variable {F U H : Type} [Field F] {N : ℕ}
  {D : Skew.Family F (Fin N) U} {R : Hubs D H} {S : Set H}
  {x : Loom F} {d : Fan (Fin N) (Fin x.a) (Fin x.h)}
  {a : ArrayFor d (Fin x.c) x.tray} {y : Answer}
  {ι : Fin x.c ⊕ Fin x.h → Fin N} {o : x.Index d} {T : Finset U} {L : ℕ}

section
open Book Groups Skew.Hubs Wedge.Recover NR53.Recovery.Labels
open NR53.Branched.Rescan.Period
variable [DecidableEq F] {δ β : ℝ} {p₀ : Solver F} {b : Argument F}
  {π σ : Fin N → ℤ} {m W j : ℕ} {w : H → ℕ}
  {Q : H → Tagged F (Fin N) (Fin (count b))} {A : Form F (Fin N → F)}
  {cost : Fin (count b) → ℤ} {B : H → Set (Fin (count b))}
  {Z : Finset (Fin N)}

structure Venue (δ : ℝ) (p₀ : Solver F) (β : ℝ) (m W j : ℕ)
    (b : Argument F) {D : Skew.Family F (Fin N) U} (R : Hubs D H) (S : Set H)
    (π σ : Fin N → ℤ) (Q : H → Tagged F (Fin N) (Fin (count b))) (w : H → ℕ) : Prop where
  pos : 0 < m
  width : m ≤ W
  labels : count b ≤ W
  axes : N ≤ W
  depth : j+1 ≤ initial b
  budget : ∃ K : Finset H, S ⊆ ↑K ∧ ∑ k ∈ K, w k ≤ m
  fuel : m ≤ initial b
  rows : ∃ L : Finset (Fin N), L.card ≤ m ∧
    ∀ i : Fin N, (sheet b).row i.val = true → i ∈ L
  full : ∃ g, input b = Packing.blankHead g
  pointer : branch b = true
  first : root b = true
  typed : Typed (sheet b) R S π σ
  nonneg : 0 ≤ β
  lower : ∀ k ∈ S,
    Realizes π σ (forget (Q k)) (stars F (R.hub k) {i | R.ofAxis i = k}) ∧
    ∀ y, Served δ p₀ β W j (w k) (child (feed b y) (R.hub k).val)
      (Q k) (R.hub k) {i | R.ofAxis i = k} π σ

/-! An invertible selected diagram visits each tagged block at most once. -/
theorem Venue.tags (v : Venue δ p₀ β m W j b R S π σ Q w)
    (f : RootFit (fill b y) R S Z T (input b).data) :
    ∑ i : ↥T, w (R.tag i.val) ≤ m := by
  classical
  obtain ⟨K,a,c⟩ := v.budget
  have z : Function.Injective (fun i : ↥T => R.tag i.val) :=
    distinct_tag (port_inj f.valid)
  rw [← Finset.sum_image (f:=w) z.injOn]
  refine le_trans (sum_le_sum_of_subset ?_) c
  intro k h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact a (f.inside _ i.property)

/-! Specialize the root program to the exact dimensions of the table, retaining a certificate of its nonlinear width charge. -/
theorem Venue.selection (v : Venue δ p₀ β m W j b R S π σ Q w)
    (h : Book.size b = N) (f : RootFit (fill b y) R S Z T (input b).data)
    (t : Typed (fill b y) R S π σ) (p : Groups.Prices R S π σ A Q cost B) :
    Supported δ p₀ β m W j (feed b y) (Groups.Result Q S Z π σ A cost) ∧
    (shortPage (feed b y)).n true + (shortPage (feed b y)).n true = Z.card + 2*T.card := by
  have e : Book.size (feed b y) = N := size_feed.trans h
  clear h
  subst N
  have g : Crown (feed b y) R S π σ Z T A Q cost B := by
    refine ⟨?_,?_,root_feed.trans v.first,fun _ _ => selector_feed _,p⟩
    · rw [sheet_feed,input_feed]; exact f
    · rw [sheet_feed]; exact t
  refine ⟨g.support (w:=w) ?_ v.nonneg (fun k s => ⟨(v.lower k s).1,(v.lower k s).2 y⟩),
    g.sizes.1⟩
  refine ⟨v.pos,v.width,v.labels,v.axes,v.depth,v.tags f,v.fuel,?_,?_,v.pointer⟩
  · obtain ⟨L,r,q⟩ := v.rows
    refine ⟨L,r,fun i s => q i ?_⟩
    rw [sheet_feed,(data_fill (i.isLt.trans_eq size_feed)).1] at s
    exact s
  · rw [input_feed]; exact v.full

end

/-! Every selected ordinary option has a different inserted pair index, and net gain is no larger than the actual change. -/
theorem inserted_le_length (o : x.Index d) (y : Answer) :
    (x.candidates y).card + (x.literals y).card ≤ x.length y := by
  have s : (x.candidates y).card + (x.literals y).card ≤
      (x.set y \ givenPairs x.p x.k).card := by
    rw [← card_disjSum]
    apply card_le_card_of_injOn (fun j : Fin x.a ⊕ Fin x.c => o.number (.inr (.inr j)))
    · intro i r
      change o.number (.inr (.inr i)) ∈ x.set y \ givenPairs x.p x.k
      rw [mem_sdiff,Loom.member,given]
      rcases i with i|i
      · rw [o.axis]
        exact ⟨(mem_filter.mp (inl_mem_disjSum.mp r)).2,by omega⟩
      rw [o.pure]
      exact ⟨(mem_filter.mp (inr_mem_disjSum.mp r)).2,by omega⟩
    intro i _ j _ t
    exact Sum.inr.inj (Sum.inr.inj (o.number.injective t))
  unfold Loom.length distance
  omega

theorem profit_le_length (x : Loom F) (y : Answer) :
    x.profit y ≤ x.length y := by
  have h : x.baseInput.decode x.start.1 = givenPairs x.p x.k := given_mask x.tray
  have s := card_sdiff_add_card_inter (x.set y) (givenPairs x.p x.k)
  have g : (x.set y ∩ givenPairs x.p x.k).card ≤
      (givenPairs x.p x.k).card := card_le_card inter_subset_right
  change (x.set y).card - (x.baseInput.decode x.start.1).card ≤ _
  rw [h]
  have l : (x.set y).card - (givenPairs x.p x.k).card ≤
      (x.set y \ givenPairs x.p x.k).card :=
    Nat.sub_le_iff_le_add.mpr (s.symm.le.trans (Nat.add_le_add_left g _))
  unfold Loom.length distance
  exact l.trans (Nat.le_add_left ..)

/-! Each selected child tip occupies a physical root position coming from a real ordinary insertion. -/
section
open Book Groups

theorem tip_location {b : Argument F} (p : Keys b a)
    (f : RootFit (fill b y) R S (fixed a y) T (input b).data)
    (i : ↥T) : R.tip i.val ∈ support d (pureAt a) (x.pureChoices y) (x.picked y) := by
  have q := (f.used (R.tip i.val)).mpr ⟨.inr (i,false),rfl⟩
  have t := (p.read (y:=y) _).mp q
  rw [union] at t
  rcases t with e|e
  · have r : R.ofAxis (R.tip i) = R.tag i := R.port_tag T (i,false)
    exact (f.reserved _ e (r.symm ▸ f.inside _ i.property)).elim
  exact e

theorem tips_small {b : Argument F} (p : Keys b a)
    (f : RootFit (fill b y) R S (fixed a y) T (input b).data) :
    T.card ≤ (x.literals y).card * 2 + (x.candidates y).card := by
  let A := (x.literals y ×ˢ (univ : Finset Bool)).image (pureAt a)
  let B := (x.candidates y).image d.pos
  have v : T.card ≤ (A ∪ B).card := by
    apply card_le_card_of_injOn R.tip
    · intro i h
      rcases tip_location p f ⟨i,h⟩ with ⟨k,r,e⟩|⟨k,r,e⟩
      · exact mem_union.mpr (.inl (mem_image.mpr
          ⟨k,mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,r⟩,mem_univ _⟩,e⟩))
      exact mem_union.mpr (.inr (mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,r⟩,e⟩))
    intro i u j t h
    have g : (⟨i,u⟩,false) = ((⟨j,t⟩,false) : ↥T × Bool) := port_inj f.valid h
    exact congrArg Subtype.val (congrArg Prod.fst g)
  have t : A.card ≤ (x.literals y).card * 2 := by
    simpa only [card_product,card_univ,Fintype.card_bool] using
      (card_image_le (s:=x.literals y ×ˢ (univ : Finset Bool)) (f:=pureAt a))
  exact v.trans ((card_union_le ..).trans (Nat.add_le_add t card_image_le))

/-! Recover the top width from ordinary gain and length, allowing a genuinely empty result. -/
section
variable {b : Argument F}

theorem root_load (v : x.From L y) (o : x.Index d)
    (p : Keys b a) (f : RootFit (fill b y) R S (fixed a y) T (input b).data) :
    (fixed a y).card + 2*T.card ≤ 6*x.length y := by
  have i := inserted_le_length o y
  have j := tips_small p f
  have w := profit_le_length x y
  rw [Extract.size v]
  omega

end

end

/-! From an actual ordinary answer to a certified root and a bound on the charged side of the reduced table. -/
section
open Book Groups Skew.Hubs Wedge.Recover NR53.Recovery.Labels
open NR53.Branched.Rescan.Period
variable [DecidableEq F] {δ β : ℝ} {p₀ : Solver F} {b : Argument F}
  {π σ : Fin N → ℤ} {m W j : ℕ} {w : H → ℕ}
  {Q : H → Tagged F (Fin N) (Fin (count b))} {A : Form F (Fin N → F)}
  {cost : Fin (count b) → ℤ} {B : H → Set (Fin (count b))}
  {Z : Finset (Fin N)}
variable {M : Format (Fin N) (Key (Fin x.a) (Fin x.h)) F D.B x.2.1}

theorem Venue.available [Fintype U] (v : Venue δ p₀ β m W j b R S π σ Q w)
    (z : Loom.Describes x d o a M) (t : Table b a M) (h : Allocation R S a ι)
    (p : Groups.Prices R S π σ A Q cost B) (u : x.From L y) :
    Supported δ p₀ β m W j (feed b y) (Groups.Result Q S (fixed a y) π σ A cost) ∧
    (shortPage (feed b y)).n true ≤ 3*x.length y := by
  obtain ⟨T,f⟩ := t.ready h (z.offered D.form u)
  obtain ⟨r,g⟩ := v.selection t.size f (t.typed_at v.typed) p
  have c := root_load u o t.toKeys f
  exact ⟨r,by omega⟩

end

end NR53.Recovery.Extract
