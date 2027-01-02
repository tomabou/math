import NR15.Root.Survivor
import NR15.Root.SeatRoster

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Partition
open NR53 NR15.Run Finset NR15.Root.Flag NR15.Root.Flag.M1
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module

variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {K : Matrix I I F} {h : I → I} {e : I → ℕ} {χ : I → Bool} {p : I → ℤ}
    {S T U V B : Finset I} {v : Seed F} {f : I → F} {l t u : Stack} {L M : List (Section I F)}
    {i j k : I} {m n a b : ℕ} {A C : Inventory F} {q : Mem Bool} {D : Mem F}

variable (s : Stored K h e χ v)
    (l₀ : Stack.Lists l (S.image e)) (t₀ : Stack.Lists t ((dark χ univ).image e))
    (q₀ : pending e T q) (g : Graded K χ Bool.not) (pr : Graded K p Neg.neg)

def Strict (K : Matrix I I F) (L : List (Section I F)) :=
  ∀ S i f, .first S i f ∈ L → ∃ j k, K j k ≠ 0

theorem Strict.append (a : Strict K L) (b : Strict K M) : Strict K (L++M) :=
  fun _ _ _ m => (List.mem_append.mp m).elim (a _ _ _) (b _ _ _)

theorem Strict.lift {L : List (Section T F)} (a : Strict (within T K) L) :
    Strict K (L.map Section.lift) := by
  intro S i f m
  obtain ⟨b,d,g⟩ := List.mem_map.mp m
  cases b with
  | second => simp [Section.lift] at g
  | first =>
    obtain ⟨j,k,r⟩ := a _ _ _ d
    exact ⟨j.val,k.val,r⟩

theorem reached_strict (b : Stars K h) (a : Reached K h S (K i) S L T) :
    Strict K L := by
  intro S j f m
  cases a with
  | stop => simp at m
  | head v _ t _ _ =>
    rcases exit_or_start b v t with ⟨j,_,k,_,w⟩|⟨j,_,w⟩
    · exact ⟨j,k,w⟩
    exact ⟨i,j,w⟩

structure Listed (K : Matrix I I F) (h : I → I) (e : I → ℕ) (χ : I → Bool)
    (p : I → ℤ) (n : ℕ) (T : Finset I) (L : List (Section I F)) (U : Finset I)
    (A : Inventory F) : Prop where
  order : OrderedParts K h n T L U
  coded : Print e L A
  tint : Toned χ p L
  strict : Strict K L

theorem Listed.cast (s : Stars K h) (o : AllOrNone h T)
    {L : List (Section T F)}
    (u : Listed (within T K) (owner o s.idem) (here T e) (here T χ) (here T p)
      n univ L ∅ A) : Listed K h e χ p n T (L.map Section.lift) ∅ A :=
  ⟨u.order.lift_full o s,u.coded.lift,u.tint.lift,u.strict.lift⟩

theorem Listed.length (a : Listed K h e χ p n T L U A) : A.1+U.card ≤ T.card := by
  rw [a.coded.1]
  have y := a.order
  clear a
  induction y with
  | nil => simp
  | @cons b S T M v c _ _ _ _ ih =>
    have t := card_sdiff_of_subset c
    have q := card_le_card c
    have p := card_pos.mpr (show b.axes.Nonempty from ⟨_,v.atPin⟩)
    rw [List.length_cons]
    omega

end NR15.Root.Partition
