import FastLDMI.Blocking.Issued

/-! Filtering the compact visible half of the address list. Every
bound below counts visits, including repeated or zero payloads. -/
namespace FastLDMI.Blocking

open LDMI Finset Layers
noncomputable section
open scoped Classical

variable {V E U : Type} 
    {c x : V} {i j : U} {k a : ℕ} {e : Option E}
    {S B : Finset V} {n : V → ℕ} {L : V → List (ℕ × E)}

namespace Deck

variable {Z : List (Slot V E)} {p : Slot V E} {a₀ b₀ : List V}


def classOf (s : Bool) (f : V → Bool) (p : Slot V E) : Bool :=
  match p.2 with
  | .source => s
  | _ => f p.1

def line (Z : List (Slot V E)) (s : Bool) (f : V → Bool) : List (Addr Z.length) :=
  ((List.finRange Z.length).filter (fun i => classOf s f (Z.get i))).map
    (fun i => addr Z.length i.val false)

theorem line_size (Z : List (Slot V E)) (s : Bool) (f : V → Bool) :
    (line Z s f).length = (Z.filter (classOf s f)).length := by
  have eq := congrArg (fun L => (L.filter (classOf s f)).length) (List.map_get_finRange Z)
  dsimp only at eq
  rw [List.filter_map,List.length_map] at eq
  rw [line,List.length_map]
  exact eq

theorem line_le (Z : List (Slot V E)) (s : Bool) (f : V → Bool) :
    (line Z s f).length ≤ Z.length := by
  rw [line_size]
  exact List.length_filter_le ..

theorem line_mem {u : Addr Z.length} {s : Bool} {f : V → Bool}
    (r : reader Z u = some (p,false)) (h : classOf s f p) : u ∈ line Z s f := by
  obtain ⟨i,a,rfl⟩ := reader_iff.mp r
  obtain ⟨m,rfl⟩ := List.getElem?_eq_some_iff.mp a
  exact List.mem_map.mpr ⟨⟨_,m⟩,List.mem_filter.mpr ⟨by simp,h⟩,rfl⟩

theorem plate_line (ss bb : List V) (n : V → ℕ) (L : V → List (ℕ × E))
    (s : Bool) (f : V → Bool) :
    (line (plate ss bb n L) s f).length =
    (if s then ss.length else 0) +
      (bb.map fun c => if f c then n c else 0).sum +
      ((bb.map fun c => if f c then n c else 0).sum +
      (bb.map fun c => if f c then (L c).length else 0).sum) := by
  simp only [line_size,plate,List.filter_append,List.length_append,List.filter_flatMap,
    List.length_flatMap,entry,dummies,exits,starts,List.filter_map,List.length_map]
  have eq {X : Type} (q : Bool) (l : List X) :
      (l.filter fun _ => q).length = if q then l.length else 0 := by
    cases q <;> simp
  simp only [Function.comp_def,classOf,eq,List.length_range]

def volume (n : V → ℕ) (L : V → List (ℕ × E)) (c : V) := n c + n c + (L c).length

variable [DecidableEq V]

theorem line_sum (s : Setup S B n L a₀ b₀) (f : V → Bool) :
    (line (plate a₀ b₀ n L) false f).length =
      ∑ c ∈ B.filter (fun c => f c), volume n L c := by
  have eq : b₀.toFinset = B := by ext; simp [s.block]
  rw [plate_line,← List.sum_toFinset _ s.uniqueB,← List.sum_toFinset _ s.uniqueB,eq,
    sum_filter]
  simp only [Bool.false_eq_true,if_false,zero_add]
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  cases f c <;> simp [volume,add_assoc]

def only (c x : V) : Bool := decide (x = c)
def except (c x : V) : Bool := decide (x ≠ c)

theorem single_line (s : Setup S B n L a₀ b₀) (m : c ∈ B) :
    (line (plate a₀ b₀ n L) false (only c)).length = volume n L c := by
  rw [line_sum s]
  simp [sum_filter,only,m]

theorem other_line (s : Setup S B n L a₀ b₀) (c : V) :
    (line (plate a₀ b₀ n L) false (except c)).length =
      ∑ b ∈ B.erase c, volume n L b := by
  rw [line_sum s]
  have a : B.filter (fun x => except c x) = B.erase c := by
    ext; simp [except,and_comm]
  rw [a]

omit [DecidableEq V] in
theorem source_line (ss bb : List V) (n : V → ℕ) (L : V → List (ℕ × E)) :
    (line (plate ss bb n L) true (fun _ => false)).length = ss.length := by
  simp [plate_line]

end Deck
end
end FastLDMI.Blocking
