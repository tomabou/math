import NR15.Root.RealmShrink

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [DecidableEq F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}
  {e : ℕ → Hall.Role (Axis I Y) F} {R V H P : Finset ℕ} {j₀ : ℕ}

structure Claim (K : Matrix (Axis I Y) (Axis I Y) F) (rank : ∀ i, Y i → ℕ)
    (o a : ∀ i, Y i) (S D : Finset (Axis I Y)) (h : Axis I Y → Axis I Y)
    (W : Finset I) (R V : Finset ℕ) (e : ℕ → Hall.Role (Axis I Y) F) (i : J)
    (x : Axis I Y) (P : Finset ℕ) : Prop extends Terminal K rank o a S D h W R V e i where
  arm : x ∈ D
  ne : x ≠ pivot I o a i
  top : ∀ y ∈ D, y ≠ pivot I o a i → priority I rank x < priority I rank y →
    ¬Try K R V e (pivot I o a i) y
  best : Best R (Hall.test K V e (pair (pivot I o a i) x) (Hall.incoming e)) P

structure Delivered (K : Matrix (Axis I Y) (Axis I Y) F) (rank : ∀ i, Y i → ℕ)
    (o a : ∀ i, Y i) (S : Finset (Axis I Y)) (W : Finset I) (V : Finset ℕ)
    (e : ℕ → Hall.Role (Axis I Y) F) (i : J) (x : Axis I Y) (P : Finset ℕ)
    (b : ∀ i,Y i) (Z : Finset I) : Prop where
  rise : Slots.Weak rank a b
  changed : a i ≠ b i
  selected : x = tip I b i
  charged : extra I o a b ∩ S = Hall.pieces P V e
  reserved : namesOf Y Z = Hall.coins P V e
  available : Z ⊆ W
  two : Z.card = 2
  accepted : Nonsingular K (next o a b Z)

theorem recover_units (v : Q ⊆ namesOf Y W) : ∃ Z ⊆ W, namesOf Y Z = Q := by
  refine ⟨W.filter (fun k => unit Y k ∈ Q),filter_subset ..,?_⟩
  ext x
  constructor
  · intro p
    obtain ⟨k,t,rfl⟩ := mem_image.mp p
    exact (mem_filter.mp t).2
  intro q
  obtain ⟨k,m,rfl⟩ := mem_image.mp (v q)
  exact mem_image.mpr ⟨_,mem_filter.mpr ⟨m,q⟩,rfl⟩

variable (w : Claim K rank o a S D h W R V e i x P)
include w

theorem Claim.ok : Hall.Ok K h (priority I rank) S (namesOf Y W) R V e
    (pair (pivot I o a i) x) P := ⟨w.trial w.arm w.ne,w.best⟩

theorem Claim.chosen :
    ∃ b Z, Delivered K rank o a S W V e i x P b Z := by
  obtain ⟨a₀,r,v,t,p⟩ := w.ok.found
  obtain ⟨Z,s,q⟩ := recover_units v
  have d : ({pivot I o a i,x} : Finset _) ⊆ D :=
    insert_subset w.last.mem (singleton_subset_iff.mpr w.arm)
  have y : Path.Choice h id {pivot I o a i,x} :=
    Path.one_choice w.last.1 ((w.last.2 _).mp w.arm) w.ne
  obtain ⟨b,g,z⟩ := w.realm.assignChoice (union_subset_union a₀ d)
    (choice_union w.file.yard.all w.block a₀ d w.split r y)
  have xb : x ∈ extra I o a b := by rw [z]; simp
  obtain ⟨c,e₀⟩ := w.last_tip w.arm w.ne
  rw [e₀] at xb
  obtain ⟨n,u⟩ := next_tip.mp xb
  refine ⟨b,Z,g,n,e₀.trans (tip_eq.mpr ⟨rfl,u⟩),by rw [z,Flag.inter_eq a₀ d w.split],
    q,s,names_card.symm.trans ((congrArg Finset.card q).trans t),?_⟩
  rw [next_eq,z,q,union_right_comm]
  rwa [Hall.attempt,pair_set] at p

end NR15.Root.Board
