import NR53.HistoryModel

/-! At the end of a class, the head pointer is valid for every future query. The running program never reads the final extent of that class. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Packing
open Finset Recovery Recovery.Book Wedge Wedge.Recover
open scoped Classical
open Sample
variable {n p : ℕ} {M : Finset (Fin n)} {E : Finset (Sample (Fin n))}
variable {F : Type} [Field F] [DecidableEq F] {q : Model M E} {c : Key M E}
  {pin : Fin n} {T P : Tagged F (Fin n) (Fin p)} {X L : Set (Fin n)}
  {π ρ τ : Fin n → ℤ} {B D₀ : Recovery.Book F} {W V : Set ℕ} {s : ℕ}

section
variable {a : Slot} {r : Pointer}
namespace Stored
variable (h : Stored q c T pin π τ X a B W)

section

include h

theorem upper (t : a.depth ≠ 0) (lim : n ≤ 4 * (massOf M+p+1)) :
    Book.available T pin X π τ a.head (some (q.node c true)) (massOf M) B W := by
  obtain ⟨u,e,b,x⟩ := h.later t
  have y : (q.node c true).m = massOf M := q.mass _
  have z := x.access (by rw [y];exact lim) b
  rw [y,Set.insert_eq_of_mem e] at z
  exact u.symm ▸ z

theorem done (eq : X = ↑(q.B c)) (lim : n ≤ 4 * (massOf M+p+1)) :
    Book.available T pin X π τ a.head (some (q.node c (q.mode c))) (massOf M) B W := by
  have z : X = ↑(q.A c) ↔ q.A c = q.B c := by rw [eq,coe_inj,eq_comm]
  by_cases b : a.depth = 0
  · have v : q.mode c = false := by simp [Ends.mode,z.mp (h.depth.mp b)]
    rw [v,(h.first b).1]
    exact (h.first b).2
  have v : q.mode c = true := by simp [Ends.mode,mt (fun e => h.depth.mpr (z.mpr e)) b]
  rw [v]
  exact h.upper b lim

end

/-! Validity of an unfinished record persists under unrelated writes and stationary changes of the pivot prices. -/
section

include h

omit h in
theorem create (e : X = ↑(q.A c)) (v : Realizes π τ (forget T) (stars F pin X))
    (u : Book.available T pin X π τ r (some (q.node c false)) (massOf M) B W) :
    Stored q c T pin π τ X (Slot.single r) B W := by
  subst X
  exact ⟨⟨T,π,v,Extends.refl _ _ _ _,u⟩,iff_of_true rfl rfl,fun _ => ⟨rfl,u⟩,
    fun b => (b rfl).elim⟩

theorem keep (eq : Set.EqOn B D₀ W) (s : W ⊆ V) :
    Stored q c T pin π τ X a D₀ V := by
  obtain ⟨P,ρ,x,g,u⟩ := h.base
  refine ⟨⟨P,ρ,x,g,u.keep eq s⟩,h.depth,fun t => ⟨(h.first t).1,(h.first t).2.keep eq s⟩,?_⟩
  intro t
  obtain ⟨r,w,y,l⟩ := h.later t
  exact ⟨r,s w,(eq w).symm.trans y,l.keep eq s⟩

theorem advance (g : Extends pin T P π ρ X X)
    (v : Realizes π τ (forget T) (stars F pin X)) : 
    Stored q c P pin ρ τ X a B W := by
  obtain ⟨U,d,x,y,u⟩ := h.base
  refine ⟨⟨U,d,x,y.trans g,u⟩,h.depth,fun t => ⟨(h.first t).1,(h.first t).2.adapt v g⟩,?_⟩
  intro t
  obtain ⟨r,w,e,l⟩ := h.later t
  exact ⟨r,w,e,l.advance g⟩

end

/-! Attach a column-only extension. The first nontrivial extension labels the lower component at depth zero. Later extensions assign entries only to the added axes. -/
section

include h

def Update (a : Slot) (s : ℕ) (X L : Set (Fin n)) (y : Mem Selector) :=
  ∀ i ∈ L, y i.val = if a.depth = 0 ∨ i ∉ X then (a.depth,s) else a.table i.val

theorem attach {y : Mem Selector} {j : ℕ}
    (f : Extends pin T P π ρ X L) (v : Realizes ρ τ (forget P) (stars F pin L))
    (ne : L ≠ X) (new : Update a s X L y) (inW : j ∈ W)
    (saved : B j = junction F n y)
    (out : Outlet P pin L (if a.depth = 0 then ∅ else X) ρ τ (q.node c true) B W s) :
    Stored q c P pin ρ τ L (a.extend j y) B W := by
  obtain ⟨U,d,x,g,u⟩ := h.base
  have t : L ≠ ↑(q.A c) := fun e => ne (Set.Subset.antisymm (e.symm ▸ g.sub) f.sub)
  refine ⟨⟨U,d,x,g.trans f,u⟩,iff_of_false (Nat.succ_ne_zero _) t,
    fun e => (Nat.succ_ne_zero _ e).elim,fun _ => ⟨rfl,inW,saved,?_⟩⟩
  change Strand P pin L ρ τ (q.node c true) B W y (a.depth+1-1)
  rw [Nat.add_sub_cancel]
  by_cases m : a.depth = 0
  · rw [ite_eq_left m] at out
    rw [m]
    apply Strand.start out v
    intro i b
    rw [new i b,ite_eq_left (.inl m),m]
  rw [ite_eq_right m] at out
  have w := (h.later m).2.2.2
  have e : a.depth-1+1 = a.depth := by omega
  apply e ▸ w.splice f v out (u:=y) _ _
  · intro i t
    rw [new i (f.sub t),ite_eq_right (not_or.mpr ⟨m,not_not.mpr t⟩)]
  intro i t d
  rw [new i t,ite_eq_left (.inr d),e]

end

end Stored
end

/-! The record of a current component is either a single tagged pair, or the unfinished chain for the component's current color. The past is only used by the proof. -/
section
variable {a : Slot} {x : Sample (Fin n)} {Y : Finset (Sample (Fin n))}

def branchKey (M : Finset (Fin n)) (E Y : Finset (Sample (Fin n))) (x : Sample (Fin n)) :=
  if h : x ∈ Y ∧ x ∈ E then some (key M h.2) else none

structure Entry (q : Model M E) (x : Sample (Fin n)) (Y : Finset (Sample (Fin n)))
    (T : Tagged F (Fin n) (Fin p)) (pin : Fin n) (π τ : Fin n → ℤ)
    (a : Slot) (B : Recovery.Book F) (W : Set ℕ) : Prop where
  past : Past M x Y
  inside : Inside M E x Y
  plain : Y = ∅ → Book.available T pin x.1 π τ a.head none (massOf M) B W
  grown : ∀ e : x ∈ Y, Stored q (key M (inside.sub e)) T pin π τ x.1 a B W
  bit : a.head.1 = true ↔ x ∈ Y

namespace Entry
variable (h : Entry q x Y T pin π τ a B W)
include h

theorem keep (eq : Set.EqOn B D₀ W) (s : W ⊆ V) :
    Entry q x Y T pin π τ a D₀ V :=
  ⟨h.past,h.inside,fun t => (h.plain t).keep eq s,fun t => (h.grown t).keep eq s,h.bit⟩

theorem pair (e : Y = ∅) : branchKey M E Y x = none ∧ 
    Book.available T pin x.1 π τ a.head none (massOf M) B W :=
  ⟨by simp [branchKey,e],h.plain e⟩

theorem branch (e : x ∈ Y) :
    branchKey M E Y x = some (key M (h.inside.sub e)) :=
  dite_eq_left ⟨e,h.inside.sub e⟩

theorem found (e : branchKey M E Y x = some c) :
    ∃ d : x ∈ Y, key M (h.inside.sub d) = c := by
  rcases h.past.last with g|d
  · rw [(h.pair g).1] at e
    contradiction
  exact ⟨d,Option.some.inj ((h.branch d).symm.trans e)⟩

theorem finish (lim : n ≤ 4 * (massOf M+p+1))
    (final : ∀ d : x ∈ Y, q.high (key M (h.inside.sub d)) = x) :
    Book.available T pin x.1 π τ a.head
      ((branchKey M E Y x).map (fun u => q.node u (q.mode u))) (massOf M) B W := by
  rcases h.past.last with g|d
  · rw [(h.pair g).1]
    exact h.plain g
  rw [h.branch d]
  apply (h.grown d).done _ lim
  rw [Ends.B,final d]

end Entry

end

/-! A sample of the current axes is indexed by the pivot side. Convert the proof of a current component into an address for a completed child. -/
section
open Skew Skew.Hubs
variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {S : Set H} {γ : Fin n → Bool} {k j : H} {i : Fin n}
  {Q : H → Tagged F (Fin n) (Fin p)} {a : H → Slot} {Y : H → Finset (Sample (Fin n))}

def point (R : Hubs D H) (γ : Fin n → Bool) (k : H) : Sample (Fin n) :=
  (univ.filter (fun i => R.ofAxis i = k),γ (R.hub k))

def rangeOf (R : Hubs D H) (S : Set H) (γ : Fin n → Bool) (pin : Fin n) : Sample (Fin n) :=
  (univ.filter (fun i => R.ofAxis i ∈ S),γ pin)

@[simp] theorem point_mem : i ∈ (point R γ k).1 ↔ R.ofAxis i = k := by simp [point]
@[simp] theorem range_mem : i ∈ (rangeOf R S γ pin).1 ↔ R.ofAxis i ∈ S := by simp [rangeOf]
theorem point_set : (↑(point R γ k).1 : Set (Fin n)) = {i | R.ofAxis i = k} := by
  ext; simp
theorem range_set : (↑(rangeOf R S γ pin).1 : Set (Fin n)) = {i | R.ofAxis i ∈ S} := by
  ext; simp

theorem points_disjoint (v : j ≠ k) : Disjoint (point R γ j).1 (point R γ k).1 :=
  disjoint_left.mpr (fun _ l r => v ((point_mem.mp l).symm.trans (point_mem.mp r)))

structure Entries (q : Model M E) (R : Hubs D H) (S : Set H) (γ : Fin n → Bool)
    (Q : H → Tagged F (Fin n) (Fin p)) (π τ : Fin n → ℤ) (Y : H → Finset (Sample (Fin n)))
    (a : H → Slot) (B : Recovery.Book F) (W : Set ℕ) : Prop where
  valid : ∀ j ∈ S, Entry q (point R γ j) (Y j) (Q j) (R.hub j) π τ (a j) B W

def routeKey (_q : Model M E) (R : Hubs D H) (γ : Fin n → Bool)
    (Y : H → Finset (Sample (Fin n))) (j : H) := branchKey M E (Y j) (point R γ j)

def arrival (q : Model M E) (R : Hubs D H) (γ : Fin n → Bool)
    (Y : H → Finset (Sample (Fin n))) := Grove.classLink (routeKey q R γ Y) q.mode

namespace Entries
variable (h : Entries q R S γ Q π τ Y a B W)
include h

theorem parts : Sample.Parts M S (point R γ) Y :=
  ⟨fun _ t => (h.valid _ t).past,fun _ _ _ _ e => points_disjoint e⟩

end Entries

end

end NR53.Packing
