import NR53.HeldPrices
import NR53.HeldPair
import NR53.HeldFrame

/-! Orient reads by a run-time flag. The same cost covers row and column updates on a rectangular board. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Held
open Finset Windows.Pending
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j h r s t w c : ℕ} {B A : Grid F}

section
variable {x : I → X} {rows cols : I → ℕ} {A₀ : I → Grid F}
  {T₀ : I → ℝ} {z : X → Board F} {g : X → Grid F}
variable {b o : X → Bool} {i j r t : X → ℕ} {a d : X → Ray F} {cap : I → ℕ}

theorem line_cells (q : Fixed F z) (s : Fixed F b)
    (v : ∀ i, Valid (rows i) (cols i) (z (x i)))
    (e : ∀ i, Short (rows i) (cols i) (cap i) (z (x i)))
    (h : Budget T) (w : ∀ i, (cap i:ℝ) ≤ T i) :
    Cells x (fun i => span (rows i) (cols i) (b (x i)))
      (fun i => span (cols i) (rows i) (b (x i))) (fun i => line (z (x i)) (b (x i))) T := by
  let J := Address (fun i => span (rows i) (cols i) (b (x i)))
    (fun i => span (cols i) (rows i) (b (x i)))
  have t := Fixed.var (F:=F) (X:=X × ℕ × ℕ)
  have l := t.fst.seq s
  refine ⟨h,?_⟩
  exact read_paid (a:=fun j : J => (x j.1,j.2.1.val,j.2.2.val)) (t.fst.seq q)
    (l.branch t.snd.fst t.snd.snd) (l.branch t.snd.snd t.snd.fst) (fun j => h j.1)
    (fun j => Source.at_cross (b:=b (x j.1)) ⟨v j.1,e j.1,j.2.1.isLt⟩ j.2.2.isLt)
    (fun j => w j.1)

/-! Each position is evaluated by a constant number of list reads and two compensated writes. The two scalar answers are stored before updating the board. -/
structure Local (n p w : ℕ) (z : Board F) (b : Bool) (r t : ℕ) (a d : Ray F) : Prop where
  valid : Valid n p z
  short : Short n p w z
  one : r < span n p b
  two : t < span n p b
  first : In (span n p b) a
  second : In (span n p b) d

theorem dst_paid {v : X → F} (q : Fixed F z) (s : Fixed F b)
    (u : Fixed F i) (l : Fixed F j) (y : Fixed F v)
    (h : Budget T) (w : ∀ i, (cap i:ℝ) ≤ T i)
    (e : ∀ k, Source (rows k) (cols k) (cap k) (z (x k)) (b (x k)) (i (x k)))
    (c : ∀ k, j (x k) < span (cols k) (rows k) (b (x k))) :
    Paid F x (fun k => dst (z (x k)) (b (x k)) (i (x k)) (j (x k)) (v (x k))) T :=
  assign_paid q (s.branch u l) (s.branch l u) y h (fun k => (e k).at_cross (c k)) w

theorem exchange_paid (q : Fixed F z) (s : Fixed F b)
    (u : Fixed F r) (v : Fixed F t) (y : Fixed F a) (g : Fixed F d) (l : Fixed F j)
    (h : Budget T) (w : ∀ i, (cap i:ℝ) ≤ T i)
    (e : ∀ k, Local (rows k) (cols k) (cap k) (z (x k)) (b (x k)) (r (x k)) (t (x k))
      (a (x k)) (d (x k)))
    (c : ∀ k, j (x k) < span (cols k) (rows k) (b (x k))) :
    Paid F x (fun k => exchange (z (x k)) (b (x k)) (r (x k)) (t (x k))
      (a (x k)) (d (x k)) (j (x k))) T := by
  have f := line_cells (x:=x) q s (fun k => (e k).valid) (fun k => (e k).short) h w
  have l₁ := f.probe_paid y (fixed_site l) (fun k => (e k).first) (fun k => site_in (c k))
  have l₂ := f.probe_paid g (fixed_site l) (fun k => (e k).second) (fun k => site_in (c k))
  have m := Fixed.var (F:=F) (X:=X × F × F)
  apply (Paid.input.pair (l₁.pair l₂)).seq
  have z' := dst_paid (x:=fun k => (x k,probe (line (z (x k)) (b (x k))) (a (x k))
    (site (j (x k))),probe (line (z (x k)) (b (x k))) (d (x k)) (site (j (x k)))))
    (m.fst.seq q) (m.fst.seq s) (m.fst.seq u) (m.fst.seq l) m.snd.fst h w
    (fun k => ⟨(e k).valid,(e k).short,(e k).one⟩) c
  have f' := Fixed.var (F:=F) (X:=(X × F × F) × Board F)
  apply (Paid.input.pair z').seq
  exact dst_paid f'.snd (f'.fst.fst.seq s) (f'.fst.fst.seq v) (f'.fst.fst.seq l)
    f'.fst.snd.snd h w (fun k => ⟨(e k).valid,(e k).short,(e k).two⟩) c

/-! A local transfer charges the opposite dimension times the short-list bound. The loop only stores at the two selected axes. -/
theorem Local.after {z : Board F} {b : Bool} {r t : ℕ} {a d : Ray F}
    (e : Local n p w z b r t a d) :
    Local n p w (rewritePair z b r t a d k) b r t a d := by
  refine ⟨?_,?_,e.one,e.two,e.first,e.second⟩
  · unfold Valid;rw [same_lists];exact e.valid
  · unfold Short;rw [same_lists];exact e.short

theorem rewritePair_paid {n₁ p₁ : X → ℕ} (m : Fixed F n₁) (n : Fixed F p₁)
    (q : Fixed F z) (s : Fixed F b) (u : Fixed F r) (v : Fixed F t)
    (y : Fixed F a) (g : Fixed F d) (h : Budget T)
    (e : ∀ k, Local (n₁ (x k)) (p₁ (x k)) (cap k) (z (x k)) (b (x k)) (r (x k)) (t (x k))
      (a (x k)) (d (x k)))
    (l : ∀ k, (span (p₁ (x k)) (n₁ (x k)) (b (x k)):ℝ) * (cap k+1:ℝ) ≤ T k) :
    Paid F x (fun k => rewritePair (z (x k)) (b (x k)) (r (x k)) (t (x k))
      (a (x k)) (d (x k)) (span (p₁ (x k)) (n₁ (x k)) (b (x k)))) T := by
  let count := fun k => span (p₁ (x k)) (n₁ (x k)) (b (x k))
  let S := fun k => rewritePair (z (x k)) (b (x k)) (r (x k)) (t (x k)) (a (x k)) (d (x k))
  have ok : Budget (fun i => (cap i+1:ℝ)) := by intro i;simp
  apply Paid.loop (n:=count) (s:=S) h ok 1 (by simpa using l)
    ((s.branch n m).paid x h) (q.paid x h)
  have f := Fixed.var (F:=F) (X:=(X × ℕ) × Board F)
  exact exchange_paid (x:=fun j : Tick count => ((x j.1,j.2.val),S j.1 j.2.val))
    f.snd (f.fst.fst.seq s) (f.fst.fst.seq u) (f.fst.fst.seq v)
    (f.fst.fst.seq y) (f.fst.fst.seq g) f.fst.snd (fun j => ok j.1)
    (fun j => le_add_of_nonneg_right zero_le_one) (fun j => (e j.1).after (k:=j.2.val))
    (fun j => j.2.isLt)

end

/-! P.26.1. A pair may depart while the rest of a chain retains its old pivot. Only the directions that remain outside the departing pair must avoid both written addresses. -/
section
variable {z : Frame F} {x : Stop F}
variable {b o : Bool} {D : Board F} {a d : Ray F} {L R : Basis F}

def Avoid (r t : ℕ) (a : Ray F) :=
  (a.1.1 ≠ r ∧ a.1.1 ≠ t) ∧ (a.1.2 ≠ r ∧ a.1.2 ≠ t)

def clearPair (L : Basis F) (r t : ℕ) : Basis F :=
  store (store L r (site r)) t (site t)

def pairBoard (z : Frame F) (b : Bool) (r t : ℕ) :=
  rewritePair z.2.1 b r t (side z b r) (side z b t) (other z b)

def peel (z : Frame F) (b : Bool) (r t : ℕ) :=
  setSide z b (pairBoard z b r t) (clearPair (side z b) r t)

structure Apart (z : Frame F) (b : Bool) (r t : ℕ) : Prop where
  one : r < width z b
  two : t < width z b
  diff : r ≠ t
  rest : ∀ i < width z b, i ≠ r → i ≠ t → Avoid r t (side z b i)

theorem Fits.clear (e : Fits n L) : Fits n (clearPair L r t) := by
  intro i h
  by_cases a : i = t
  · subst i;rw [clearPair,store_same];exact site_in h
  rw [clearPair,store_other _ _ a]
  by_cases l : i = r
  · subst i;rw [store_same];exact site_in h
  rw [store_other _ _ l];exact e i h

theorem Apart.matches (u : Apart z b r t) :
    Matches z b (pairBoard z b r t) (clearPair (side z b) r t) := by
  intro i l j e
  by_cases h : i = t
  · subst i
    rw [clearPair,store_same,probe_sites,pairBoard,line_rewrite u.diff]
    simp [e,u.diff.symm]
  rw [clearPair,store_other _ _ h]
  by_cases g : i = r
  · subst i
    rw [store_same,probe_sites,pairBoard,line_rewrite u.diff]
    simp [e]
  rw [store_other _ _ g]
  obtain ⟨⟨a,c⟩,⟨d,f⟩⟩ := u.rest i l g h
  simp only [probe,site,pairBoard,line_rewrite u.diff,ite_eq_left e,ite_eq_right a,
    ite_eq_right c,ite_eq_right d,ite_eq_right f]

theorem Stored.peel (v : Stored z w) : Stored (Held.peel z b r t) w := by
  apply v.change _ _ (v.fit b).clear
  · unfold Valid pairBoard;rw [same_lists];exact v.good
  · unfold Short pairBoard;rw [same_lists];exact v.short

end

/-! The transfer changes two direction records in constant time after the scalar writes. It never scans the other directions on the affected side. -/
section
variable {x : I → X} {rows cols : I → ℕ} {A₀ : I → Grid F}
  {T₀ : I → ℝ} {z : X → Board F} {g : X → Grid F}
variable {b o : X → Bool} {i j r t : X → ℕ} {a d : X → Ray F} {cap : I → ℕ}
variable {f : X → Frame F} {L : X → Basis F} {u : X → Mem Bool}

theorem fixed_side (q : Fixed F f) (s : Fixed F b) :
    Fixed F (fun i => side (f i) (b i)) :=
  s.branch q.snd.snd.fst q.snd.snd.snd

theorem fixed_setSide (q : Fixed F f) (s : Fixed F b) (l : Fixed F z) (g : Fixed F L) :
    Fixed F (fun i => setSide (f i) (b i) (z i) (L i)) :=
  q.fst.pair (l.pair (s.branch (g.pair q.snd.snd.snd) (q.snd.snd.fst.pair g)))

theorem fixed_clearPair (q : Fixed F L) (s : Fixed F r) (l : Fixed F t) :
    Fixed F (fun i => clearPair (L i) (r i) (t i)) :=
  (q.put s (fixed_site s)).put l (fixed_site l)

theorem peel_paid (q : Fixed F f) (s : Fixed F b) (g : Fixed F r) (l : Fixed F t)
    (h : Budget T) (v : ∀ k, Stored (f (x k)) (cap k))
    (e : ∀ k, Apart (f (x k)) (b (x k)) (r (x k)) (t (x k)))
    (w : ∀ k, (other (f (x k)) (b (x k)):ℝ) * (cap k+1:ℝ) ≤ T k) :
    Paid F x (fun k => peel (f (x k)) (b (x k)) (r (x k)) (t (x k))) T := by
  have a := fixed_side q s
  have d := rewritePair_paid (x:=x) q.fst.fst q.fst.snd q.snd.fst s g l (a.get g) (a.get l) h
    (fun k => ⟨(v k).good,(v k).short,(e k).one,(e k).two,
      (v k).fit _ _ (e k).one,(v k).fit _ _ (e k).two⟩) w
  have m := Fixed.var (F:=F) (X:=X × Board F)
  exact (Paid.input.pair d).thenFixed
    (fixed_setSide (m.fst.seq q) (m.fst.seq s) m.snd
      (m.fst.seq (fixed_clearPair a g l))) h

end

end NR53.Held
