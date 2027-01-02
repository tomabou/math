import NR53.Duel

/-! The two low directions come from scalar scans. A high comparison
reads the entries of both columns and scans the resulting minors. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Buffered.Duel
open Finset UMP.Root
variable {F : Type} [Field F] [DecidableEq F]
variable {I : Type*} {X : Type} {T : I → ℝ}

theorem fixed_live {d : X → Test F} {i : X → ℕ} (v : Fixed F d) (z : Fixed F i) :
    Fixed F (fun t => live (d t) (i t)) :=
  ((v.snd.fst.fst.get z).lt v.fst.fst.fst).both
    ((v.snd.snd.fst.get z).isZero.neg.either (v.snd.snd.snd.get z).isZero.neg)

theorem fixed_diff {d : X → Test F} {i j : X → ℕ} (v : Fixed F d) (z : Fixed F i)
    (w : Fixed F j) : Fixed F (fun t => diff (d t) (i t) (j t)) :=
  (((v.snd.snd.fst.get z).mul (v.snd.snd.snd.get w)).sub
    ((v.snd.snd.fst.get w).mul (v.snd.snd.snd.get z))).isZero.neg

theorem paid_seek {n : X → ℕ} {v : X × ℕ → Bool} (u : Fixed F n) (g : Fixed F v)
    (a : I → X) (h : Budget T) (le : ∀ i, (n (a i):ℝ) ≤ T i) :
    Paid F a (fun i => seek (n (a i)) (fun j => v (a i,j))) T :=
  u.minimum u (g.branch Fixed.right (Fixed.left.seq u)) a h le

theorem paid_choices (d : I → Test F) (h : Budget T) (le : ∀ i, (width (d i):ℝ) ≤ T i) :
    Paid F d (fun i => (alpha (d i),gamma (d i))) T := by
  have z := Fixed.var (F := F) (X := Test F)
  have a : Paid F d (fun i => alpha (d i)) T :=
    paid_seek z.fst.fst.snd (fixed_live Fixed.left Fixed.right) d h le
  have v := Fixed.var (F := F) (X := Test F × ℕ)
  have w := Fixed.var (F := F) (X := (Test F × ℕ) × ℕ)
  exact a.pair ((Paid.input.pair a).seq (paid_seek v.fst.fst.fst.snd
    ((fixed_live w.fst.fst w.snd).both (fixed_diff w.fst.fst w.fst.snd w.snd))
      _ h le))

theorem fixed_wedge {u v : X → Mem F} {a i : X → ℕ} (p : Fixed F u)
    (q : Fixed F v) (c : Fixed F a) (k : Fixed F i) :
    Fixed F (fun z => wedge (u z) (v z) (a z) (i z)) :=
  ((p.get c).mul (q.get k)).sub ((p.get k).mul (q.get c))

theorem sameMinimum {n : ℕ} {u v : ℕ → ℕ} (h : ∀ i < n, u i = v i) :
    leastTime n n u = leastTime n n v := by
  have w (x) : x ≤ leastTime n n u ↔ x ≤ leastTime n n v := by
    rw [least_iff,least_iff]
    apply and_congr_right
    intro _
    exact forall_congr' fun i => forall_congr' fun b => by rw [h i b]
  exact le_antisymm ((w _).mp le_rfl) ((w _).mpr le_rfl)

theorem paid_second (d : I → Test F) (j : I → ℕ)
    (e : ∀ i, top (d i) (alpha (d i)) < height (d i)) (h : Budget T)
    (le : ∀ i, (height (d i):ℝ)*((data (d i)).1+1:ℝ) ≤ T i) :
    Paid F (fun i => (d i,alpha (d i),j i))
      (fun i => lead (height (d i))
        (wedge (ray (d i) (alpha (d i))) (ray (d i) (j i)) (top (d i) (alpha (d i))))) T := by
  let m := fun i => data (d i)
  let r := fun i => height (d i)
  have z := Paid.input (F := F) (T := T) (a := fun i => (d i,alpha (d i),j i))
  have a := z.fst.fst.snd
  have b := z.fst.fst.fst.fst
  have u := (a.pair (b.pair z.snd.fst)).seq (paid_col m r _ h le)
  have v := (a.pair (b.pair z.snd.snd)).seq (paid_col m r _ h le)
  have c := (z.fst.snd.fst.fst.pair z.snd.fst).thenFixed (Fixed.left.get Fixed.right) h
  have t := b.pair (c.pair (u.pair v))
  let A := ℕ × ℕ × Mem F × Mem F
  have w := Fixed.var (F := F) (X := A)
  have y := Fixed.var (F := F) (X := A × ℕ)
  have g := fixed_wedge y.fst.snd.snd.fst y.fst.snd.snd.snd y.fst.snd.fst y.snd
  have l (i) : (r i:ℝ) ≤ T i :=
    (le_mul_of_one_le_right (by positivity) (by simp)).trans (le i)
  apply (t.seq (w.fst.minimum w.fst
    (Fixed.by_test g.isZero y.fst.fst y.snd) _ h l)).congr
  intro i
  unfold lead
  apply sameMinimum
  intro k hk
  have atA : (d i).2.1.1 (alpha (d i)) < (d i).1.1.1 := e i
  have atK : k < (d i).1.1.1 := hk
  simp only [colAt,wedge,tab,r,height,atA,atK,↓reduceIte,ray,column,top,data,m]
  rfl

end NR53.Buffered.Duel
