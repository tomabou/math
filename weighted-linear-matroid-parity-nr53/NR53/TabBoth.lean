import NR53.PaidLoop

/-! Two arrays written in the same loop, with a configurable starting offset. -/
set_option autoImplicit false
namespace NR53
variable {I : Type*} {X Y Z F : Type} [Field F] [DecidableEq F]
variable {a : I → X} {n : I → ℕ} {T U : I → ℝ}

def tabFrom (y : Y) (s n : ℕ) (f : ℕ → Y) : Mem Y :=
  fun i => if s ≤ i ∧ i < s+n then f (i-s) else y

theorem tabFrom_next (y : Y) (s n : ℕ) (f : ℕ → Y) :
    store (tabFrom y s n f) (s+n) (f n) = tabFrom y s (n+1) f := by
  funext i
  by_cases e : i = s+n
  · subst i;simp [tabFrom]
  rw [store_other _ _ e]
  simp only [tabFrom]
  split_ifs <;> first | rfl | omega

def tabBoth (y : Y × Z) (s n : ℕ) (f : ℕ → Y × Z) :=
  (tabFrom y.1 s n (fun i => (f i).1),tabFrom y.2 s n (fun i => (f i).2))

theorem Paid.tabBoth {base : I → Y × Z} {f : I → ℕ → Y × Z}
    (s : ℕ) (ht : Budget T) (hu : Budget U) (k : ℕ)
    (bound : ∀ i, n i * U i ≤ k * T i)
    (count : Paid F a n T) (init : Paid F a base T)
    (value : Paid F (fun j : Tick n => (a j.1,j.2.val))
      (fun j => f j.1 j.2.val) (fun j => U j.1)) :
    Paid F a (fun i => NR53.tabBoth (base i) s (n i) (f i)) T := by
  let st := fun i j => NR53.tabBoth (base i) s j (f i)
  apply Paid.loop (s := st) ht hu k bound count
  · exact (init.fst.thenFixed Fixed.var.empty ht |>.pair
      (init.snd.thenFixed Fixed.var.empty ht)).congr (by
      intro i; apply Prod.ext <;> funext j <;> simp [st,NR53.tabBoth,tabFrom])
  · have u : Budget (fun j : Tick n => U j.1) := fun _ => hu _
    let arg := fun j : Tick n => ((a j.1,j.2.val),st j.1 j.2.val)
    have h := Paid.input (F := F) (a := arg) (T := fun j => U j.1)
    have v := (h.snd.pair h.fst.snd).pair (h.fst.seq value)
    let t := Fixed.var (F := F) (X := ((Mem Y × Mem Z) × ℕ) × Y × Z)
    let pos := (Fixed.num s).inc t.fst.snd
    exact (v.thenFixed ((t.fst.fst.fst.put pos t.snd.fst).pair
      (t.fst.fst.snd.put pos t.snd.snd)) u).congr (fun j =>
        Prod.ext (tabFrom_next (base j.1).1 s j.2.val (fun i => (f j.1 i).1))
          (tabFrom_next (base j.1).2 s j.2.val (fun i => (f j.1 i).2)))

end NR53
