import Rank2.Forest.Archive

/-!
# Consumption of saved discrepancies
A saved partner either supplies an obstruction on a different current
tree, or it has been merged. When all have been merged the exterior
table lies in the maintained space outside its own columns.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Archive
open Internal Circuit Space
open scoped Classical

variable {m p : ℕ} {K I L : Type} [Field K] [Fintype I]
    {O Y : Memory m p} {H : Tracks O Y} {A : Archive O}
    {C C₀ : Mid m K} {R R₀ : EntryTable m p K} {v u : Probe p K}
    {U : Matrix I (Line m) K} {F : Matrix L (Line m) K}

def entry (t : Ticket O) : Entrance m p := ⟨t.1,t.2.2.badge true⟩

theorem Valid.entrance (ha : A.Valid C R u) (H : Tracks O Y)
    {i : Fin m} {t : Ticket O} (ht : A.second i = some t) (hi : Y.forest.active i = false) :
    (entry t).Valid Y.forest.active (Board.place C R v u) i :=
  ⟨hi,(Memo.badge_ok (t := true) (ha.second _ _ ht)).mono H.carry.monotone⟩

theorem Full.second (ha : A.Full C₀ R₀ u)
    (hs : MainSpace H (C₀*O.forest.Q C₀ (R₀*u)) C (R*v) F U)
    {i : Fin m} (hi : Y.forest.active i = false) (he : A.second i = none) (j : Fin 2) :
    Spans U (atRow (C*Y.forest.Q C (R*v)) (i,j)) := by
  have hn : O.forest.active i = false := Bool.eq_false_iff.mpr fun hh =>
    Bool.noConfusion (hi.symm.trans (H.carry.monotone i hh))
  exact Space.second hs.core (ha.absent i hn he j)

def Absorbed (A : Archive O) (H : Tracks O Y) (j : Y.nodes) :=
  ∀ i, H.whereAt i = j → ∀ k ∈ A.routes i, H.whereAt k = j

theorem Full.third (h : A.Full C₀ R₀ u)
    (hs : MainSpace H (C₀*O.forest.Q C₀ (R₀*u)) C (R*v) F U)
    (ha : H.Aligned (R₀*u) (R*v)) (ho : O.Original C₀ R₀ u)
    (hy : Y.Prepared C R v) {j : Y.forest.Chosen} (hn : A.Absorbed H j) :
    Matches (Space.block (Y.forest.set j)) U (Y.forest.crossTable C (R*v) j) :=
  hs.agrees ha ho hy.valid j (fun i _ => h.partners i) hn

structure External (A : Archive O) (H : Tracks O Y) (j : Y.nodes) where
  i : O.nodes
  k : ↥(A.routes i)
  inside : H.whereAt i = j
  different : H.whereAt k.val ≠ j

theorem external_exists {j : Y.nodes} (hn : ¬A.Absorbed H j) :
    Nonempty (External A H j) := by
  unfold Absorbed at hn
  push Not at hn
  obtain ⟨i,hi,k,hk,hd⟩ := hn
  exact ⟨⟨i,⟨k,hk⟩,hi,hd⟩⟩

def ray {j : Y.nodes} (e : External A H j) : Ray m p :=
  ⟨O.forest.inPivot e.i,(A.third e.i e.k).arm,true,
    (A.third e.i e.k).memo.outer true (Y.forest.set j)⟩

theorem Valid.exterior (ha : A.Valid C R u) (ho : O.Original C₀ R₀ u)
    {j : Y.nodes} (e : External A H j) :
    (ray e).Valid Y.forest.active (Y.forest.set j) C R v u := by
  have he : Inside (O.forest.set e.i) (Y.forest.set j) := by
    rw [←congrArg Y.forest.set e.inside]
    exact H.carry.move e.i
  have hn : Apart (O.forest.set e.k) (Y.forest.set j) :=
    fun i hi => Y.cover.apart _ _ e.different i (H.carry.move _ i hi)
  exact ⟨he _ (ho.input e.i).1,he _ (A.third e.i e.k).inside,
    (Memo.outer_ok (t := true) (ha.third _ _) hn).mono H.carry.monotone⟩

end Rank2.Forest.Archive
