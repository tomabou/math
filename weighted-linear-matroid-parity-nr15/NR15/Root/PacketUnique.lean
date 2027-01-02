import NR15.Root.TicketOrder

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


namespace Net
open NR15.DP
variable {f g x y z w : I → F} {L M : List (Gate I F)}
  {P V R Q : Finset ℕ} {A : Columns F}
  {D : ℕ → I → F} {a b c d : Col F} {r : F} {i j k : ℕ}

theorem equal_cols (w : Pair V A a b P)
    (m : i ∈ P ∩ V) (n : j ∈ P ∩ V) (t : ∀ k ∈ P, A i k = A j k) : i = j := by
  by_contra d
  obtain ⟨x,q,_⟩ := w.interpolate (Pi.single i 1) 0 0
  have y := (q i m).symm.trans ((read_congr (fun _ _ => rfl) t).trans (q j n))
  simpa [Pi.single_eq_of_ne (Ne.symm d)] using y

theorem equal_rows (w : Pair V A a b P)
    (m : i ∈ P) (n : j ∈ P) (t : ∀ k ∈ P ∩ V, A k i = A k j)
    (u : a i = a j) (v : b i = b j) : i = j := by
  by_contra d
  let x : Col F := Pi.single i 1 - Pi.single j 1
  have y (c : Col F) (p : c i = c j) : DP.read P x c = 0 := by
    have h : DP.read P x c =
        DP.read P (Pi.single i 1) c - DP.read P (Pi.single j 1) c := by
      simp [x,DP.read,sub_mul,sum_sub_distrib]
    rw [h,read_single m,read_single n,p,sub_self]
  have l := w.inject x (fun k t' => y _ (t k t')) (y _ u) (y _ v)
  simpa [x,d] using l i m

variable {u v : Token I F} {X Y : List (Token I F)} {E B : Deck I F}
    {η : ℕ → Finset I}

def tags (X : List (Token I F)) : Finset ℕ := (X.map Prod.snd).toFinset

@[simp] theorem mem_tags : i ∈ tags X ↔ ∃ u ∈ X, u.2 = i := by simp [tags]

structure Packet (K : Matrix I I F) (V : Finset ℕ) (A : Columns F)
    (D : ℕ → I → F) (η : ℕ → Finset I) (R : Finset ℕ) (X : List (Token I F)) : Prop where
  order : sorted X
  later : ∀ u ∈ X, ∀ j ∈ R, j < u.2
  transit : ∀ u ∈ X, u.2 ∈ V
  column : ∀ u ∈ X, Links D R (A u.2) u.1.1.1
  row : ∀ u ∈ X, D u.2 = emits K u.1.1.2
  value : ∀ u ∈ X, η u.2 = u.1.2
  zero : ∀ u ∈ X, ∀ v ∈ X, A u.2 v.2 = 0
  fresh : ∀ u ∈ X, ∀ j ∈ R ∩ V, A j u.2 = 0
  copy : ∀ u ∈ X, ∀ v ∈ X, u.1.1.1 = v.1.1.1 ∨ D u.2 = D v.2

variable (p : Packet K V A D η R X)
include p

theorem Packet.notMem (m : u ∈ X) : u.2 ∉ R := fun t => (p.later _ m _ t).false

theorem Packet.unique (t : P ⊆ R ∪ tags X) (w : Pair V A a b P)
    (c : Links D P a x) (d : Links D P b y)
    (m : u ∈ X) (n : v ∈ X) (i : u.2 ∈ P) (j : v.2 ∈ P) : u.2 = v.2 := by
  rcases p.copy _ m _ n with e|e
  · refine equal_cols w (mem_inter.mpr ⟨i,p.transit _ m⟩) (mem_inter.mpr ⟨j,p.transit _ n⟩) ?_
    intro k q
    rcases mem_union.mp (t q) with h|h
    · rw [p.column _ m _ h,p.column _ n _ h,e]
    obtain ⟨l,z,rfl⟩ := mem_tags.mp h
    rw [p.zero _ m _ z,p.zero _ n _ z]
  refine equal_rows w i j ?_ (by rw [c _ i,c _ j,e]) (by rw [d _ i,d _ j,e])
  intro k q
  obtain ⟨g,h⟩ := mem_inter.mp q
  rcases mem_union.mp (t g) with r|r
  · rw [p.fresh _ m _ (mem_inter.mpr ⟨r,h⟩),p.fresh _ n _ (mem_inter.mpr ⟨r,h⟩)]
  obtain ⟨l,z,rfl⟩ := mem_tags.mp r
  rw [p.zero _ z _ m,p.zero _ z _ n]

theorem Packet.quiet (t : P ⊆ R) (m : u ∈ X) :
    ∀ j ∈ insert u.2 P ∩ V, A j u.2 = 0 := by
  intro j a
  obtain ⟨f,q⟩ := mem_inter.mp a
  rcases mem_insert.mp f with rfl|b
  · exact p.zero _ m _ m
  exact p.fresh _ m _ (mem_inter.mpr ⟨t b,q⟩)

end Net
end NR15.Root.Flag
