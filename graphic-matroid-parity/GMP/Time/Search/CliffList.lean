import GMP.Time.Search.CliffEnd

/-!
# The elementary branch vertices represented by a compressed route
-/

namespace GMP.Search.Cliff

open GMP.Cost GMP.Queries.Digit

namespace Strip

def keep (p : Strip) (i : ℕ) := decide (i < p.length ∧ (p.score i).2 = p.owner)

def path (p : Strip) (i j : ℕ) :=
  (((List.range' (i+1) (j-i)).filter p.keep).map p.node)

def validZone (p : Strip) (z : Zone) :=
  (∃ i h, h < p.columns ∧ p.moves i h ∧ p.selected i ∧ z = p.band i h) ∨
  (∃ i, i+1 < p.length ∧ (p.score i).1 < (p.score (i+1)).1 ∧
    p.selected (i+1) ∧ z = p.fork (i+1))

structure Expands (p : Strip) (f : Zone → List ℕ) : Prop where
  span : ∀ i h, h < p.columns → p.moves i h →
    f (p.band i h) = (List.range' (i+1) (2^h)).map p.node
  branch : ∀ i, i < p.length → f (p.fork i) = [p.node i]

variable {p : Strip} {i j k h : ℕ} {l : List Zone} {f : Zone → List ℕ}

theorem range_append (a : i ≤ j) (b : j ≤ k) :
    List.range' (i+1) (j-i) ++ List.range' (j+1) (k-j) = List.range' (i+1) (k-i) := by
  simpa only [one_mul,show i+1+(j-i) = j+1 by omega,show j-i+(k-j) = k-i by omega] using
    (List.range'_append (s:=i+1) (m:=j-i) (n:=k-j) (step:=1))

theorem path_append (p : Strip) (a : i ≤ j) (b : j ≤ k) :
    p.path i k = p.path i j ++ p.path j k := by
  rw [path,path,path,← range_append a b,List.filter_append,List.map_append]

theorem window {n t : ℕ} (h : t ∈ List.range' (i+1) n) :
    i < t ∧ t ≤ i+n := by
  obtain ⟨w,f,q⟩ := List.mem_range'.mp h
  rw [one_mul] at q; omega

theorem keep_span (u : p.moves i h) {t : ℕ} (w : t ∈ List.range' (i+1) (2^h)) :
    p.keep t = true ↔ (p.score i).2 = p.owner := by
  obtain ⟨a,b⟩ := window w
  have eq := p.fixed a.le b u.2
  simp [keep,← eq,b.trans_lt u.1]

theorem expand_span (e : p.Expands f) (a : h < p.columns) (u : p.moves i h) :
    (p.only i (p.band i h)).flatMap f = p.path i (i+2^h) := by
  simp only [path,Nat.add_sub_cancel_left,only]
  by_cases q : (p.score i).2 = p.owner
  · have on : (List.range' (i+1) (2^h)).filter p.keep = List.range' (i+1) (2^h) :=
      List.filter_eq_self.mpr fun _ h => (keep_span u h).mpr q
    simp [q,on,e.span _ _ a u]
  have off : (List.range' (i+1) (2^h)).filter p.keep = [] :=
    List.filter_eq_nil_iff.mpr fun _ h ok => q ((keep_span u h).mp ok)
  simp [q,off]

end Strip

end GMP.Search.Cliff

