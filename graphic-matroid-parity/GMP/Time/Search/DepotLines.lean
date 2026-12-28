import GMP.Time.Search.DepotArchive

/-!
# The subsequence of tickets for any physical graph identifier
-/

namespace GMP.Search.Depot

open GMP.Cluster hiding Shape
open GMP.Cost hiding keep
open GMP.Queries.Digit
open GMP.Search.Geometry hiding Site

open Wire Wire.Piece Wire.Locker
open Atlas
open scoped Classical
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d t : ℕ} {g : Rates} {z z' : Rack} {w : Canopy.Plan} {k : TypeId} {y : Pattern}  {q : Ink} {x : Tickets} {y' : Batch}  {m : Canopy.Store} {b : Site} {idx : VEB.Index} {c n : ℕ} {f : Four} {p l : Piece} {v : Mini.Kit} {r : Vectors.Array2} {L : List Piece} {u : Rows} {o : Parcel.Directory} {T : ℕ}

def line (s i : ℕ) (l : List Ticket) := l.filter (fun y => decide (y.1 = (s,i)))

noncomputable def cards (z : Rack) (i : ℕ) := (archive z i).map (note z.site i)

theorem line_append (s i : ℕ) (l m : List Ticket) :
    line s i (l++m) = line s i l ++ line s i m := List.filter_append ..

theorem line_note (s j : ℕ) (a : Site) (i : ℕ) (L : List Piece) :
    line s j (L.map (note a i)) = if a.site = s ∧ i = j then L.map (note a i) else [] := by
  by_cases u : a.site = s ∧ i = j
  · rw [ite_eq_left u,line,List.filter_eq_self]
    intro y w
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp w
    simpa [note] using u
  rw [ite_eq_right u,line,List.filter_eq_nil_iff]
  intro y w
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp w
  simpa [note] using u

theorem line_keep (s j : ℕ) (a : Site) (i : ℕ) (L : List Piece) (x : Tickets) :
    line s j (keepNote x a i L).toList =
      line s j x.toList ++ (if a.site = s ∧ i = j then L.map (note a j) else []) := by
  simp only [keepNote,List.toList_toArray,line_append,line_note]
  by_cases e : i = j
  · rw [e]
  simp [e]

theorem keep_prefix (x : Tickets) (a : Site) (i : ℕ) (L : List Piece) :
    x.toList <+: (keepNote x a i L).toList := ⟨L.map (note a i),by simp [keepNote]⟩

theorem issue_prefix (a : Site) (i : ℕ) (x : Tickets) (L : List Piece) (t : ℕ) :
    x.toList <+: (issue a i x L t).toList := by
  induction t with
  | zero => exact List.prefix_refl _
  | succ t ih => exact ih.trans (keep_prefix ..)

theorem line_issue (s j : ℕ) (a : Site) (i : ℕ) (x : Tickets) (L : List Piece) (t : ℕ) :
    line s j (issue a i x L t).toList = line s j x.toList ++
      (if a.site = s ∧ i ≤ j ∧ j < i+t then (keep a j L).map (note a j) else []) := by
  induction t with
  | zero => simp [issue]
  | succ t ih =>
    rw [issue,line_keep,ih,List.append_assoc]
    by_cases l : i+t = j
    · subst j
      simp
    have e : j < i+(t+1) ↔ j < i+t := by omega
    simp [e,l]

theorem draft_prefix (z : Rack) (p : Piece) (f : Four) (x : Tickets) (t : ℕ) :
    x.toList <+: (draft z p f x t).toList := by
  induction t with
  | zero => exact List.prefix_refl _
  | succ t ih =>
    rw [draft]
    split
    · exact ih
    exact ih.trans (keep_prefix ..)

theorem line_draft (s j : ℕ) (z : Rack) (p : Piece) (f : Four) (x : Tickets) (t : ℕ) :
    line s j (draft z p f x t).toList = line s j x.toList ++
      (if z.site.site = s ∧ Visited f t j then
        (keep z.site j [p]).map (note z.site j) else []) := by
  induction t with
  | zero => simp [draft,Visited]
  | succ t ih =>
    rw [draft]
    by_cases q : item f t = j
    · subst j
      by_cases c : Visited f t (item f t)
      · rw [ite_eq_left c,ih]
        simp [visited_succ,c]
      rw [ite_eq_right c,line_keep,ih]
      simp [visited_succ,c]
    by_cases c : Visited f t (item f t)
    · rw [ite_eq_left c,ih]
      simp [visited_succ,q]
    rw [ite_eq_right c,line_keep,ih]
    simp [visited_succ,q]

end GMP.Search.Depot

