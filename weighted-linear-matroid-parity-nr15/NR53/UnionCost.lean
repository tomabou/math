import NR53.ParentPath
import NR53.LinkMany

/-! Access to a component is a bounded chain of scalar probes. -/
set_option autoImplicit false
namespace NR53.Union
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}

theorem fixed_read {a : X → Mem ℕ} {i : X → ℕ} (u : Fixed F a) (k : Fixed F i) :
    Fixed F (fun x => read (a x) (i x)) :=
  Fixed.by_test ((u.get k).eq (.num 0)) k ((u.get k).dec (.num 1))

theorem fixed_up {h : X → Links} {i : X → ℕ} (u : Fixed F h) (k : Fixed F i) :
    Fixed F (fun x => up (h x) (i x)) := fixed_read u.fst k

theorem fixed_key {h : X → Links} {i : X → ℕ} (u : Fixed F h) (k : Fixed F i) :
    Fixed F (fun x => key (h x) (i x)) := fixed_read u.snd.snd k

theorem fixed_mass {h : X → Links} {i : X → ℕ} (u : Fixed F h) (k : Fixed F i) :
    Fixed F (fun x => mass (h x) (i x)) := (u.snd.fst.get k).inc (.num 1)

theorem fixed_link {h : X → Links} {i j a : X → ℕ} (u : Fixed F h) (p : Fixed F i)
    (q : Fixed F j) (c : Fixed F a) : Fixed F (fun x => link (h x) (i x) (j x) (a x)) :=
  (u.fst.put q (p.inc (.num 1))).pair
    ((u.snd.fst.put p ((fixed_mass u p).inc (u.snd.fst.get q))).pair
      (u.snd.snd.put p (c.inc (.num 1))))

theorem paid_root {a : I → X} {h : I → Links} {n i : I → ℕ}
    (u : Paid F a h T) (v : Paid F a n T) (p : Paid F a i T)
    (t : Budget T) (e : ∀ j, (n j:ℝ) ≤ T j) :
    Paid F a (fun j => root (h j) (n j) (i j)) T := by
  have z := Fixed.var (F := F) (X := ((Links × ℕ × ℕ) × ℕ) × ℕ)
  exact (u.pair (v.pair p)).seq
    (Fixed.right.fst.payScan Fixed.right.snd (fixed_up z.fst.fst.fst z.snd) _ t e)

theorem paid_find {a : I → X} {h : I → Links} {n i : I → ℕ}
    (u : Paid F a h T) (v : Paid F a n T) (p : Paid F a i T)
    (t : Budget T) (e : ∀ j, (n j:ℝ) ≤ T j) :
    Paid F a (fun j => find (h j) (n j) (i j)) T :=
  (u.pair (paid_root u v p t e)).thenFixed (fixed_key Fixed.left Fixed.right) t

/-! Each list item pays for two traversals of the union forest and
a bounded number of scalar comparisons and pointer edits. -/
theorem fixed_combine : Fixed F (fun a : Links × ℕ × ℕ => combine a.1 a.2.1 a.2.2) := by
  have v := Fixed.var (F := F) (X := Links × ℕ × ℕ)
  have u := v.fst
  have i := v.snd.fst
  have j := v.snd.snd
  have c := fixed_key u i
  exact Fixed.by_test (i.eq j) u (Fixed.by_test ((fixed_mass u i).lt (fixed_mass u j))
    (fixed_link u j i c) (fixed_link u i j c))

theorem paid_merge {a : I → X} {h : I → Links} {n i j : I → ℕ}
    (u : Paid F a h T) (v : Paid F a n T) (p : Paid F a i T) (q : Paid F a j T)
    (t : Budget T) (e : ∀ k, (n k:ℝ) ≤ T k) :
    Paid F a (fun k => merge (h k) (n k) (i k) (j k)) T :=
  (u.pair ((paid_root u v p t e).pair (paid_root u v q t e))).thenFixed fixed_combine t

theorem paid_many (h : I → Links) (n i : I → ℕ) (p : I → Ids)
    (t : Budget T) (q : ∀ k, 1 ≤ n k) (e : ∀ k, ((p k).1:ℝ)*n k ≤ T k) :
    Paid F (fun k => (h k,n k,i k,p k)) (fun k => many (h k) (n k) (i k) (p k)) T := by
  have g : Budget (fun k => (n k:ℝ)) := fun k => by dsimp only; exact_mod_cast q k
  exact Tape.paid_fold (f := fun k z j => merge z (n k) (i k) j) t g
    Paid.input.snd.snd.snd Paid.input.fst e
    (paid_merge Paid.input.snd.fst Paid.input.fst.snd.fst
      Paid.input.fst.snd.snd.fst Paid.input.snd.snd (fun k => g k.1) (fun _ => le_rfl))

end NR53.Union
