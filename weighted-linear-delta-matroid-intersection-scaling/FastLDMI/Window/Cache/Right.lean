import FastLDMI.Window.Cache.Recent

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}
variable {y y₁ : Notebook V K}
variable {h : V} {o : Option (Option V)}
variable {w : V → Record V} {keep : V → Bool} {b₀ : Record V}

namespace Desk

def answer (i : V) (n : ℕ) (x : K) (v : Option V) : Contact V :=
  if n < 1 ∧ x ≠ 0 then some (i,none) else v.map fun j => (i,some j)

omit [DecidableEq K] in
theorem live_right (u : Context M q c p s) (x : n < s.stamp j)
    (e : s.row D (some j) i ≠ 0) : j ∈ paired q s n i :=
  mem_filter.mpr ⟨mem_univ _,x,u.grade (Nat.lt_of_le_of_lt (Nat.zero_le _) x) e⟩

theorem answer_ok (u : Context M q c p s) (w : l.toFinset = paired q s n i)
    (z : Marked s.stamp (fun j => s.row D (some j) i ≠ 0) l a) (g : V → ℕ) :
    Best g s.rank (rightOf s D {i} n) (answer i n (D.c i) a) := by
  rw [answer]
  split
  · rename_i y
    refine ⟨⟨mem_singleton_self _,y⟩,?_⟩
    rintro ⟨j,b⟩ ⟨m,d,_⟩
    obtain rfl := mem_singleton.mp m
    exact ⟨le_rfl,fun _ => Nat.lt_of_le_of_lt (Nat.zero_le _) d⟩
  rename_i h
  have x (j : V) (k : n < s.stamp j) (e : s.row D (some j) i ≠ 0) :
      j ∈ l := List.mem_toFinset.mp (w.symm ▸ live_right u k e)
  cases a with
  | none =>
    rintro ⟨j,a⟩ ⟨m,d,y⟩
    obtain rfl := mem_singleton.mp m
    cases a with
    | none => exact h ⟨d,y⟩
    | some j => exact z _ (x j d y) y
  | some j =>
    obtain ⟨r,t,m⟩ := z
    have b : j ∈ paired q s n i := w ▸ List.mem_toFinset.mpr r
    refine ⟨⟨mem_singleton_self _,(mem_filter.mp b).2.1,t⟩,?_⟩
    rintro ⟨k,a⟩ ⟨w,d,y⟩
    obtain rfl := mem_singleton.mp w
    cases a with
    | none => exact (h ⟨d,y⟩).elim
    | some j => exact ⟨le_rfl,fun _ => m _ (x _ d y) y⟩

def laterOnly (d : Desk V K) (e : Bank V K) (p : Keys V) (n : ℕ) (i : V) :=
  let l := d.recent p i n
  let a := pickFirst (fun j => d.discover e i (some j)) l.value
  (⟨answer i n (e.c i) a.value,l.cost+a.cost+steps [.read,.read,.read,.read,.jump,.read,.write,
    .read,.read,.read,.read,.read,.jump,.read,.write,.read,.read,.read,.read,.jump,.read,.read,
    .jump,.read,.jump,.read,.jump,.read,.write,.write,.write]⟩ : Result (Contact V))

theorem Plays.laterOnly (v : d.Plays D s R p) (u : Context M q c p s) (o : e.Serves D κ)
    (i : V) (n : ℕ) (g : V → ℕ) :
    Best g s.rank (rightOf s D {i} n) (d.laterOnly e p n i).value ∧
    (d.laterOnly e p n i).cost ≤ (100+2*κ)*((paired q s n i).card+1) := by
  obtain ⟨w,a,r,t⟩ := v.recent u.keys i n
  obtain ⟨y,m⟩ := mark_ok (u := fun j => d.discover e i (some j))
    (F := fun j => s.row D (some j) i ≠ 0) (κ := 34+2*κ)
    (fun j => by simp [discover,(v.consult o ..).1])
    (fun j => by have b := (v.consult o i (some j)).2
                 simp only [discover,steps,List.length_nil,List.length_cons]; omega) w
  rw [r] at m
  simp only [Desk.laterOnly,o.source,steps,List.length_nil,List.length_cons]
  refine ⟨answer_ok u a y g,?_⟩
  simp only [mul_add,add_mul,mul_one] at m ⊢
  omega

/-- If the source already touches this coordinate, no confirmed
column can precede it. This branch keeps isolated artificial
coordinates out of the delayed comparison count. -/
def inspect (d : Desk V K) (e : Bank V K) (p : Keys V) (n : ℕ) (i : V) :=
  if n < 1 ∧ e.c i ≠ 0 then
    (⟨some (i,none),steps [.read,.read,.jump,.read,.read,.read,.read,.jump,.read,.read,
      .write,.write,.write]⟩ : Result (Contact V))
  else
    let r := d.laterOnly e p n i
    ⟨r.value,r.cost+steps [.read,.read,.jump,.read,.read,.read,.read,.jump,.read,.read,
      .read,.read,.read,.jump,.read,.write]⟩

end Desk

def scans (D : Data V K) (q : V → ℤ) (s : State V K) (n : ℕ) (i : V) :=
  if n < 1 ∧ D.c i ≠ 0 then 0 else (paired q s n i).card

theorem Desk.Plays.inspect (v : d.Plays D s R p) (u : Context M q c p s) (o : e.Serves D κ)
    (i : V) (n : ℕ) (g : V → ℕ) :
    Best g s.rank (rightOf s D {i} n) (d.inspect e p n i).value ∧
    (d.inspect e p n i).cost ≤ (116+2*κ)*(scans D q s n i+1) := by
  simp only [Desk.inspect,scans,o.source,steps,List.length_nil,List.length_cons]
  split
  · rename_i y
    refine ⟨⟨⟨mem_singleton_self _,y⟩,?_⟩,by simp only [mul_one,zero_add];omega⟩
    rintro ⟨j,b⟩ ⟨m,d,_⟩
    obtain rfl := mem_singleton.mp m
    exact ⟨le_rfl,fun _ => Nat.lt_of_le_of_lt (Nat.zero_le _) d⟩
  obtain ⟨x,h⟩ := v.laterOnly u o i n g
  refine ⟨x,?_⟩
  dsimp only
  simp only [mul_add,add_mul,mul_one] at h ⊢
  omega

end
end FastLDMI.Gliding
