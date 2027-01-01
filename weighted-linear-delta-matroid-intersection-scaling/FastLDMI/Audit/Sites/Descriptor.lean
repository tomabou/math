import FastLDMI.Audit.Sparse
import FastLDMI.Arms.Coordinates.Pour

/-!
The address list is the zone. Its cached length and pointer survive the
`collect` in the costed code. `Label.site`, `project` and `Chart.view` are
denotations only. `Ready` refers to the *result* of a checked operation,
never to an instruction that filters the full axis. The sparse membership
array, if needed, is written in the same loop by `Sparse.fill_exact`.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

structure Label (V K : Type) where
  rows : List V
  pivot : V
  normal : V → K

def Label.site (a : Label V K) : Site V K :=
  ⟨a.rows.toFinset, a.pivot, a.normal⟩

abbrev project (L : List (Label V K)) := L.map Label.site

def Ready (d : Axis V) (l : List V) := l = order d l.toFinset
def Named (d : Axis V) (L : List (Label V K)) := ∀ a ∈ L, Ready d a.rows

theorem ready (d : Axis V) (s : Finset V) : Ready d (order d s) := by
  simp [Ready]

theorem Ready.len {l : List V} (b : Ready d l) : l.length = l.toFinset.card :=
  (congrArg List.length b).trans (length_order _ _)

theorem Ready.nodup {l : List V} (b : Ready d l) : l.Nodup :=
  b.symm ▸ order_nodup d l.toFinset

theorem Label.unique {a b : Label V K} (p : Ready d a.rows) (q : Ready d b.rows)
    (w : a.site = b.site) : a = b := by
  cases a; cases b
  simp only [site,Site.mk.injEq] at w
  exact Label.mk.injEq _ _ _ _ _ _ |>.mpr ⟨p.trans ((congrArg (order d) w.1).trans q.symm),w.2⟩

theorem Named.cons {a : Label V K} {L : List (Label V K)} :
    Named d (a::L) ↔ Ready d a.rows ∧ Named d L := by
  simp only [Named, List.forall_mem_cons]

theorem Named.append {L R : List (Label V K)} :
    Named d (L++R) ↔ Named d L ∧ Named d R := by
  simp only [Named, List.forall_mem_append]

theorem Named.unique {L R : List (Label V K)} (p : Named d L) (q : Named d R)
    (w : project L = project R) : L = R := by
  induction L generalizing R with
  | nil => simpa [project] using w
  | cons a L ih =>
    match R with
    | [] => simp [project] at w
    | b::R =>
      obtain ⟨x,y⟩ := Named.cons.mp p
      obtain ⟨u,v⟩ := Named.cons.mp q
      simp only [project,List.map_cons,List.cons.injEq] at w
      exact congrArg₂ List.cons (Label.unique x u w.1) (ih y v w.2)

structure Chart (V K : Type) (n : ℕ) where
  labels : Fin n → Label V K
  live : Finset (Fin n)
  rest : List V

def Chart.view (M : Chart V K n) : Report V K n :=
  ⟨fun i => (M.labels i).site,M.live,M.rest.toFinset⟩

def Chart.OK (d : Axis V) (M : Chart V K n) : Prop :=
  (∀ i, Ready d (M.labels i).rows) ∧ Ready d M.rest

def keep (p : Fin n → V) (test : Fin n → Bool) : Measured (List V) :=
  let r := collect p test (List.finRange n)
  ⟨r.result,r.time + steps [.read,.jump,.read,.write]⟩

theorem keep_exact (p : Fin n → V) (test : Fin n → Bool) :
    (keep p test).result.toFinset = (select p test).result ∧
    (keep p test).time = (select p test).time := ⟨rfl, rfl⟩

theorem keep_ready (d : Axis V) (s : Finset V)
    (test : Fin (order d s).length → Bool) :
    Ready d (keep (point d s) test).result := select_order d s test

theorem keep_sparse (z : Sparse.Buffer V) (p : Fin n → V) (test : Fin n → Bool) :
    let e := Sparse.select z p test
    let q := keep p test
    Sparse.valid e.result ∧ e.result.rows = q.result ∧ e.time = q.time ∧
      ∀ x, Sparse.hit e.result x = ⟨decide (x ∈ q.result.toFinset),5⟩ :=
  ⟨(Sparse.select_exact z p test).1,(Sparse.fill_exact z p test _).2.1,
    (Sparse.select_exact z p test).2⟩

end FastLDMI.Audit.Sites
