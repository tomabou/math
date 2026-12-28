import GMP.Time.Search.Timeline
import GMP.Time.Search.Each

/-!
# Appending an ordered roll of labels

An item carries a name, the newly computed level, and one bit telling
whether it receives a search slot. The same roll will be used for path
generation and recording frozen labels.
-/

namespace GMP.Search.Roll

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Timeline

abbrev Item := ℕ × ℕ × Bool
abbrev Data := Array Item

def blank : Item := (0,0,false)

def step (w : Item × Timeline.Table) : Run Timeline.Table :=
  branch (ret w.1.2.2)
    (fun _ => Timeline.write (w.2,w.1.2.1,w.1.1))
    (fun _ => ret w.2)

theorem step_checked : Checked Bit step := by certify_cost [Timeline.write_checked]

def register := Each.run step blank

theorem register_checked : Checked Bit register :=
  Each.checked (.pair .index (.pair .index .bit)) step_checked _

variable {n m : ℕ} {x : Node n m} {v : VL (Node n m)} {z : Timeline.Table}
  {xs : List (Node n m)} {lev : Node n m → ℕ} {live : Node n m → Bool} {d : Data}

def mark (lev : Node n m → ℕ) (live : Node n m → Bool) (x : Node n m) : Item :=
  (num x,lev x,live x)

def encode (lev : Node n m → ℕ) (live : Node n m → Bool) (xs : List (Node n m)) :=
  (xs.map (mark lev live)).toArray

theorem push_nil (v : VL (Node n m)) (lev : Node n m → ℕ) : v.push [] lev = v := by
  cases v; simp [VL.push]

theorem push_one (v : VL (Node n m)) (lev : Node n m → ℕ) (x : Node n m) :
    v.push [x] lev = v.push [x] (fun _ => lev x) := by
  simp [VL.push]
  funext j; simp only [List.filter_cons,List.filter_nil]

theorem push_more (v : VL (Node n m)) (lev : Node n m → ℕ) (x : Node n m)
    (xs : List (Node n m)) :
    (v.push [x] lev).push xs lev = v.push (x::xs) lev := by
  unfold VL.push
  congr 1
  funext j
  dsimp only
  rw [List.append_assoc,← List.filter_append]
  rfl

theorem apply_spec (a : Stores z v)
    (small : ∀ x ∈ xs, lev x < Tree.capacity n m)
    (fresh : ∀ x ∈ xs, ∀ p, x ∉ v.bucket p)
    (nd : xs.Nodup) :
    let out := Each.applyAll step (xs.map (mark lev live)) z
    Stores out.1 (v.push (xs.filter live) lev) ∧
      out.2 + amount out.1 ≤ 78*xs.length + amount z := by
  induction xs generalizing z v with
  | nil => simp [Each.applyAll,ret,a,push_nil]
  | cons x xs ih =>
    obtain ⟨away,nd'⟩ := List.nodup_cons.mp nd
    have limit := small _ List.mem_cons_self
    have other := fun u hu => small u (List.mem_cons_of_mem _ hu)
    have later := fun u hu => fresh u (List.mem_cons_of_mem _ hu)
    cases flag : live x
    · obtain ⟨b,c⟩ := ih a other later nd'
      have sk : step (mark lev live x,z) = (z,1) := by simp [step,mark,branch,ret,flag]
      simp only [List.map_cons,Each.applyAll,sk,Cost.bind,List.filter_cons,flag,
        Bool.false_eq_true,ite_false,List.length_cons]
      exact ⟨b,by omega⟩
    · have more : Stores (set z (lev x) (num x)) (v.push [x] lev) := by
        rw [push_one]
        exact a.one limit (fresh _ List.mem_cons_self)
      have rest (u : Node n m) (hu : u ∈ xs) (p : ℕ) : u ∉ (v.push [x] lev).bucket p := by
        intro mem
        rcases VL.mem_push.mp mem with old|⟨one,_⟩
        · exact later u hu p old
        exact away (List.mem_singleton.mp one ▸ hu)
      obtain ⟨b,c⟩ := ih more other rest nd'
      have take : step (mark lev live x,z) =
          (set z (lev x) (num x),(Timeline.write (z,lev x,num x)).2 + 1) := by
        simp [step,mark,branch,ret,flag,Timeline.write_val]
      simp only [List.map_cons,Each.applyAll,take,Cost.bind,List.filter_cons,flag,
        ite_true,List.length_cons]
      rw [push_more] at b
      have price := a.cost limit (num x)
      exact ⟨b,by omega⟩

theorem register_spec (a : Stores z v)
    (small : ∀ x ∈ xs, lev x < Tree.capacity n m)
    (fresh : ∀ x ∈ xs, ∀ p, x ∉ v.bucket p)
    (nd : xs.Nodup) (out : d = encode lev live xs) :
    (register (d,z)).1.1 = d ∧
    Stores (register (d,z)).1.2 (v.push (xs.filter live) lev) ∧
    (register (d,z)).2 + amount (register (d,z)).1.2 ≤ 4 + 81*xs.length + amount z := by
  obtain ⟨b,c⟩ := apply_spec (live := live) a small fresh nd
  subst d
  rw [register,Each.run_eq]
  simp only [encode,List.toList_toArray,List.size_toArray,List.length_map,true_and]
  exact ⟨b,by omega⟩

end GMP.Search.Roll
