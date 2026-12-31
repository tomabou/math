import NR53.Replacement

/-! Cost of the outgoing and incoming lists and their inverse tables. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.Swap
open Elim
variable {F : Type} [Field F] [DecidableEq F] {s : ℝ}
  {I : Type*} {X : Type} {T : I → ℝ}

theorem fixed_axis {p : X → ℕ} {a : X → Roster} {i : X → ℕ}
    (l : Fixed F p) (u : Fixed F a) (k : Fixed F i) :
    Fixed F fun x => basisId (p x) (a x) (i x) := by
  have d := (Fixed.num 2).times u.fst.fst
  have b := u.fst.snd.get (k.quot (.num 2))
  have g := ((Fixed.num 2).times b).inc (k.rem (.num 2))
  exact Fixed.by_test (k.lt d) g
    (((Fixed.num 2).times l).inc (u.snd.fst.snd.get (k.dec d)))

theorem fixed_removes {p : X → ℕ} {a : X → Roster} {v : X → Answer} {i : X → ℕ}
    (l : Fixed F p) (u : Fixed F a) (z : Fixed F v) (k : Fixed F i) :
    Fixed F fun x => removes (p x) (a x) (v x) (i x) := by
  have t := fixed_axis l u k
  have n := (Fixed.num 2).times l
  exact (Fixed.by_test (t.lt n) (z.fst.get (t.quot (.num 2))) (z.snd.get (t.dec n))).neg

theorem paid_diff (r p : I → ℕ) (a : I → Roster) (v : I → Answer)
    (h : Budget T) (m : ∀ i, (r i:ℝ) ≤ T i) :
    Paid F (fun i => (r i,p i,a i,v i)) (fun i => difference (r i) (p i) (a i) (v i)) T := by
  have t := Fixed.var (F := F) (X := ℕ × ℕ × Roster × Answer)
  have l := Fixed.var (F := F) (X := (ℕ × ℕ × Roster × Answer) × ℕ)
  have g := l.fst.snd
  exact t.fst.enumerate (fixed_removes g.fst g.snd.fst g.snd.snd l.snd) _ h m

theorem paid_insertions (p : I → ℕ) (a : I → Roster) (d : I → Ids)
    (h : Budget T) (m : ∀ i, ((d i).1:ℝ) ≤ T i) :
    Paid F (fun i => (p i,a i,d i)) (fun i => insertions (p i) (a i) (d i)) T := by
  have t := Fixed.var (F := F) (X := ℕ × Roster × Ids)
  have l := Fixed.var (F := F) (X := (ℕ × Roster × Ids) × ℕ)
  exact t.snd.snd.fst.payTab (.num 0)
    (fixed_axis l.fst.fst l.fst.snd.fst (l.fst.snd.snd.snd.get l.snd)) _ h m

theorem paid_addresses (r p : I → ℕ) (a a' : I → Roster) (u v : I → Answer)
    (h : Budget T) (m : ∀ i, (r i:ℝ) ≤ T i)
    (l : ∀ i, ((difference (r i) (p i) (a i) (v i)).1:ℝ) ≤ T i)
    (k : ∀ i, ((difference (r i) (p i) (a' i) (u i)).1:ℝ) ≤ T i) :
    Paid F (fun i => (r i,p i,a i,a' i,u i,v i))
      (fun i => addresses (r i) (p i) (a i) (a' i) (u i) (v i)) T := by
  have t := Paid.input (F := F) (a := fun i => (r i,p i,a i,a' i,u i,v i)) (T := T)
  have f := t.snd.snd
  have z := f.snd.snd
  have d := (t.fst.pair (t.snd.fst.pair (f.fst.pair z.snd))).seq (paid_diff r p a v h m)
  have c := (t.fst.pair (t.snd.fst.pair (f.snd.fst.pair z.fst))).seq (paid_diff r p a' u h m)
  have e := (t.snd.fst.pair (f.snd.fst.pair c)).seq (paid_insertions p a' _ h k)
  have j := Fixed.var (F := F) (X := Ids)
  have b := Fixed.var (F := F) (X := Ids × ℕ)
  have inv := d.seq (Refine.paid_last j.fst (b.fst.snd.get b.snd) _ h l)
  let Y := ℕ × ℕ × Roster × Answer × Mem ℕ × Mem ℕ
  have w := Fixed.var (F := F) (X := Y)
  have y := Fixed.var (F := F) (X := Y × ℕ)
  have g := y.fst.snd
  have M := g.snd.snd.snd
  have new := Fixed.branch (fixed_removes g.fst g.snd.fst g.snd.snd.fst y.snd)
    (M.fst.get (M.snd.get y.snd)) (fixed_axis g.fst g.snd.fst y.snd)
  have B := (t.fst.pair (t.snd.fst.pair (f.fst.pair (z.snd.pair (e.pair inv))))).seq
    (Refine.paid_last w.fst new _ h m)
  exact d.pair (e.pair B)

end NR53.Ordinary.Swap
