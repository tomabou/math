import GMP.Time.Search.Transit

/-!
# No missed or repeated registrations

Row uniqueness is needed separately from uniqueness of a graph
path. Duplicate marks reached at the same layer are removed by
the responsibility bit in the materialized row.
-/

namespace GMP.Search.Geometry.Flight

open GMP.Cluster GMP.Structures.Generation

def sites (s : Store) (N K d : ℕ) (w : Signed) (i : ℕ) :=
  if w.1 then atPoint s N K d (points w.2).1 i else atPath s N K d (brush w.2) i

def registers (a : Array Row) (t i : ℕ) :=
  ∃ u, a[t]? = some u ∧ u.1 = i ∧ u.2.1 = true

def Script (s : Store) (N K H d : ℕ) (w : Signed) (a : Array Row) :=
  Reads a (4*steps H d) (course s N K d (steps H d) w)

variable {s : Store} {N K H d i j e f h k r t u : ℕ} {p : Ink} {w : Signed} {a : Array Row}

theorem enabled_iff (N i k : ℕ) (b : Bool) (y : Four) :
    enabled N i k b y = true ↔ N < i ∧ responsible b y = k := by
  simp [enabled]

theorem path_registration :
    (path s N K d w k h).1 = i ∧ (path s N K d w k h).2.1 = true ↔
      position s K d (track s w k) h = i ∧ N < i ∧
      responsible w.1 (tokens s d i (brush w.2)) = k := by
  simp only [path,record,enabled_iff]
  exact and_congr_right fun eq => by rw [eq]

theorem script_iff (ok : Script s N K H d w a) :
    registers a t i ↔ t < 4*steps H d ∧
      position s K d (track s w (t/steps H d)) (t%steps H d) = i ∧ N < i ∧
      responsible w.1 (tokens s d i (brush w.2)) = t/steps H d := by
  constructor
  · rintro ⟨u,hit,eq,v⟩
    have lt := Array.getElem?_eq_some_iff.mp hit |>.choose
    rw [ok.1] at lt
    rw [ok.2 _ lt,Option.some.injEq] at hit
    subst u
    exact ⟨lt,path_registration.mp ⟨eq,v⟩⟩
  rintro ⟨lt,good⟩
  exact ⟨_,ok.2 _ lt,path_registration.mpr good⟩

theorem Script.payload {row : Row} (ok : Script s N K H d w a) (h : a[t]? = some row) :
    row.2.2 = (kind s d row.1 (points w.2).1,pattern s d row.1 (brush w.2)) := by
  have lt := Array.getElem?_eq_some_iff.mp h |>.choose
  rw [ok.1] at lt
  rw [ok.2 _ lt,Option.some.injEq] at h
  subst row
  rfl

theorem seen (reg : registers a t i) (ok : Script s N K H d w a) : sites s N K d w i := by
  obtain ⟨_,eq,big,_⟩ := (script_iff ok).mp reg
  unfold sites
  unfold track direction at eq
  split
  next h =>
    rw [ite_eq_left h] at eq
    exact ⟨big,_,eq⟩
  next h =>
    rw [ite_eq_right h] at eq
    exact ⟨big,_,ticket_listed _ _,_,eq⟩

variable (L : Layout s N K H)
include L

theorem once (hd : 0 < d) (ok : Script s N K H d w a)
    (v : registers a t i) (z : registers a u i) : t = u := by
  obtain ⟨_,first,big,c⟩ := (script_iff ok).mp v
  obtain ⟨_,last,_,b⟩ := (script_iff ok).mp z
  have same := same_stage L hd (big.trans_eq first.symm) (first.trans last.symm)
  have x := Nat.div_add_mod t (steps H d)
  rw [← c,b,same,Nat.div_add_mod] at x
  exact x.symm

theorem canonical (g : Incidence s N) (hw : legal N w) (haveSite : sites s N K d w i) :
    let k := responsible w.1 (tokens s d i (brush w.2))
    N < i ∧ ∃ h, position s K d (track s w k) h = i := by
  unfold sites at haveSite
  unfold track direction responsible
  split at haveSite
  next h => simp only [h,ite_true]; exact haveSite
  next h =>
    simp only [ite_eq_right h]
    obtain ⟨big,f,mem,h,rfl⟩ := haveSite
    have m : marked s (brush w.2) (position s K d f h) :=
      ⟨_,mem,contains L (mark_valid g hw.2 mem) _ _⟩
    exact ⟨big,h,route_unique L (first_owns m d)⟩

theorem complete (hd : 0 < d) (g : Incidence s N) (hw : legal N w)
    (ok : Script s N K H d w a) (haveSite : sites s N K d w i) :
    ∃! t, registers a t i := by
  let k := responsible w.1 (tokens s d i (brush w.2))
  obtain ⟨big,h,eq⟩ := canonical L g hw haveSite
  have ht := within L hd (big.trans_eq eq.symm)
  have kt := responsible_lt w.1 (tokens s d i (brush w.2))
  have lt := Indexing.Codec.push_range kt ht
  obtain ⟨q,l⟩ := Indexing.Codec.pop_push (q := k) ht
  have one : registers a (steps H d*k+h) i := by
    rw [script_iff ok,q,l]
    exact ⟨lt,eq,big,rfl⟩
  exact ⟨_,one,fun _ h => once L hd ok h one⟩

end GMP.Search.Geometry.Flight

