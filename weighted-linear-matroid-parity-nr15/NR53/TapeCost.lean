import NR53.Tape

/-! The linear cost of reversing only the retained suffix. -/
set_option autoImplicit false
namespace NR53.Tape
open Finset
variable {V : Type} {F : Type} [Field F] [DecidableEq F]
    {I : Type*} {T : I → ℝ}

theorem fixed_nil {X : Type} : Fixed F (fun _ : X => nil) :=
  (Fixed.num 0).pair (Fixed.num 0).empty

theorem fixed_push {X : Type} {p : X → Ids} {x : X → ℕ}
    (a : Fixed F p) (b : Fixed F x) :
    Fixed F fun i => push (p i) (x i) :=
  (a.fst.inc (.num 1)).pair (a.snd.put a.fst b)

theorem fixed_size : Fixed F glueSize := by
  have v := Fixed.var (F := F) (X := Ids × Ids × ℕ)
  exact v.fst.fst.inc (v.snd.fst.fst.dec v.snd.snd)

theorem fixed_at : Fixed F (fun t : (Ids × Ids × ℕ) × ℕ => glueAt t.1 t.2) := by
  have v := Fixed.var (F := F) (X := (Ids × Ids × ℕ) × ℕ)
  have p := v.fst.fst
  have q := v.fst.snd.fst
  exact Fixed.by_test (v.snd.lt p.fst) (p.snd.get v.snd)
    (q.snd.get ((q.fst.dec (.num 1)).dec (v.snd.dec p.fst)))

theorem paid_glue (w : I → Ids × Ids × ℕ) (h : Budget T)
    (le : ∀ i, (glueSize (w i) : ℝ) ≤ T i) : Paid F w (fun i => glue (w i)) T :=
  (fixed_size.paid w h).pair (fixed_size.payTab (.num 0) fixed_at w h le)

/-! Scatter indicators for a list of identifiers. Repeated identifiers
incur all their writes, and still set just one bit. -/
def mark (f : ℕ → ℕ) (p : Ids) : Mem Bool :=
  scan (fun _ => false) (fun j a => store a (f (p.2 j)) true) p.1

theorem mark_iff (f : ℕ → ℕ) (p : Ids) (i : ℕ) :
    mark f p i = true ↔ ∃ j < p.1, f (p.2 j) = i := by
  obtain ⟨n,u⟩ := p
  change scan (fun _ => false) (fun j a => store a (f (u j)) true) n i = true ↔ ∃ j < n, f (u j) = i
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan,store]
    by_cases e : i = f (u n)
    · exact iff_of_true (by simp [e]) ⟨n,by omega,e.symm⟩
    · rw [ite_eq_right e,ih]
      constructor
      · rintro ⟨j,t,rfl⟩
        exact ⟨j,by omega,rfl⟩
      · rintro ⟨j,t,w⟩
        have : j ≠ n := by rintro rfl; exact e w.symm
        exact ⟨j,by omega,w⟩

theorem mark_raw (f : ℕ → ℕ) (e : V → ℕ) (p : List V) (i : ℕ) :
    mark f (raw e p) i = true ↔ ∃ x ∈ p, f (e x) = i := by
  rw [mark_iff]
  constructor
  · rintro ⟨j,t,w⟩
    change j < p.length at t
    rw [at_id _ _ _ t] at w
    exact ⟨p[j],List.getElem_mem t,w⟩
  · rintro ⟨x,u,w⟩
    obtain ⟨j,t,rfl⟩ := List.mem_iff_getElem.mp u
    exact ⟨j,t,by rw [at_id _ _ _ t,w]⟩

theorem paid_mark (f : ℕ → ℕ) (q : Fixed F f) (p : I → Ids) (h : Budget T)
    (le : ∀ i, ((p i).1 : ℝ) ≤ T i) :
    Paid F p (fun i => mark f (p i)) T := by
  have v := Fixed.var (F := F) (X := (Ids × ℕ) × Mem Bool)
  exact Fixed.payScan Fixed.left (Fixed.bit false).empty
    (v.snd.put ((v.fst.fst.snd.get v.fst.snd).seq q) (.bit true)) p h le

end NR53.Tape
