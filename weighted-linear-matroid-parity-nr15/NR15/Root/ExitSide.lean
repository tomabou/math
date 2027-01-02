import NR15.Root.BeginComplete
import NR15.Last.Result

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Exit
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}
open Stroll Marks Port Gate.Track
variable [DecidableEq F] {γ : Plain I Y → Bool} {id : Plain I Y → ℕ}
    {v : Port.View F} {y₀ y₁ : Port.Answer} {s t : Stack}
    {l n m : ℕ} {D₀ D₁ : Port.Factors F} {A L : Grid F} {ε : ℝ}
    {N R G X₀ k₀ k₁ p₀ q₀ p₁ q₁ p₂ q₂ : ℕ}
    {kit : Kit} {level : Level} {cache cache' : Cache F} {rep : Gate.Horizon.Report F}
    {P H : Finset ℕ} {H₀ : Finset J} {V₀ : Finset I}
    {u u₁ u₂ u₃ : Place (Axis I Y) F} {j₀ : ℕ}
    {δ : 0 < ε} {s₀ : Phase.Pair F} {bench : Cargo.Desk F}

variable {thin sum bill : ℕ}



variable {z₀ : Last.Answer} {d : Bool} {V : Finset I}
    (r : Record M W U o a rank γ id v y₀)

def num (id : Plain I Y → ℕ) (k : I) := id (.inl (.inl k))
def select (v : View F) (q : Port.Answer) (d : Bool) (j : ℕ) :=
  (decide (kind v j = 0) && q.2.2 j) && decide (decide (j < black v) = d)
def side (v : View F) (q : Port.Answer) (d : Bool) :=
  Spine.picked (listBelow (total v)) (select v q d)

theorem quick_side (d : Bool) : Quick F (fun x : View F × Port.Answer => total x.1)
    (fun x => side x.1 x.2 d) := by
  have z : Quick F (fun x : View F × Port.Answer => total x.1)
      (fun x => (x,listBelow (total x.1))) :=
    (Quick.fixed _ Fixed.var).pair (quick_list (by circuit))
  refine z.seq (show Quick F (fun y : (View F × Port.Answer) × Stack => y.2.1)
    (fun y => Spine.picked y.2 (select y.1.1 y.1.2 d)) from ?_) (fun _ => rfl)
  exact Stack.paid_take _ Fixed.right
    (show Fixed F (fun y : ((View F × Port.Answer) × Stack) × ℕ =>
      select y.1.1.1 y.1.1.2 d y.2) by circuit) (Quick.unit _)
    (fun _ => le_add_of_nonneg_right zero_le_one)

include r
theorem ink (p : k ∈ W) :
    decide (num id k < black v) = color γ (unit Y k) :=
  Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq];exact r.color (.inl (.inl k)) p)

theorem sets (d : Bool) : sideOf (color γ) (W \ U) (num id) d =
    (range (total v)).filter (fun i => select v y₀ d i = true) := by
  ext j
  simp only [mem_filter,mem_range,select,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨k,p,rfl⟩ := mem_image.mp h
    obtain ⟨a,e⟩ := mem_filter.mp p
    have b := (mem_sdiff.mp a).1
    exact ⟨r.lt (u:=.inl (.inl k)) b,⟨r.kind (.inl (.inl k)) b,
      (r.current.live _ b).mpr a⟩,(ink r b).trans e⟩
  rintro ⟨a,⟨b,c⟩,e⟩
  obtain ⟨l,h,rfl⟩ := r.bij.surjOn a
  rw [r.kind _ h] at b
  rcases l with (k|j)|i
  · exact mem_image.mpr ⟨k,mem_filter.mpr
      ⟨(r.current.live _ h).mp c,(ink r h).symm.trans e⟩,rfl⟩
  · simp [Port.sort] at b
  simp [Port.sort] at b

theorem lists (d : Bool) :
    Stack.Lists (side v y₀ d) (sideOf (color γ) (W \ U) (num id) d) := by
  rw [sets r]
  exact Chain.take_lists (listed_below _) _
theorem sides :
    Disjoint (sideOf (color γ) (W \ U) (num id) true)
      (sideOf (color γ) (W \ U) (num id) false) := by
  rw [sets r,sets r,Finset.disjoint_left]
  simp [select]
  intros;assumption
theorem count :
    (sideOf (color γ) (W \ U) (num id) true).card +
      (sideOf (color γ) (W \ U) (num id) false).card ≤ W.card := by
  rw [←card_union_of_disjoint (sides r)]
  refine (card_le_card (show _ ⊆ W.image (num id) from ?_)).trans card_image_le
  exact union_subset (image_mono _ ((filter_subset ..).trans sdiff_subset))
    (image_mono _ ((filter_subset ..).trans sdiff_subset))

theorem reading (f : Board.Display M W U o a rank id v D₀) :
    Reading (remaining M o a U) (color γ) (W \ U) (num id)
      (Port.base (clearGrid v D₀ y₀)) := by
  refine ⟨r.form,r.graded,?_,?_⟩
  · intro i m j n t
    exact Sum.inl.inj (Sum.inl.inj (r.bij.injOn (show present W o (.inl (.inl i)) from
      (mem_sdiff.mp m).1) (show present W o (.inl (.inl j)) from (mem_sdiff.mp n).1) t))
  intro i m j n _ _
  have h := (r.clear f) _ (at_unit.mpr m) _ (at_unit.mpr n)
  unfold clearGrid Vault.dumped at h
  rw [Vault.nil_access] at h
  exact h

end NR15.Root.Board.Exit
