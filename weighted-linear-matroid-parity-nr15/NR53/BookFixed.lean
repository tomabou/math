import NR53.Book

/-! Typed raw page access and scalar selector logic. Child pointers share the original whole directory without copying its contents. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Finset Substitute Substitute.Pool NR53.Recovery.Labels
variable {F W : Type} [Field F] [DecidableEq F] {J K : Type*} {δ : ℝ}
open Force
namespace Book
variable {a : Argument F} {r : Panel.Reply} {P : Page F}

section
variable {X : Type} {v : X → Argument F} {i : X → ℕ}

theorem fixed_page (q : Fixed F v) : Fixed F (fun j => page (v j)) :=
  q.fst.snd.snd.get q.fst.snd.fst.snd.fst

theorem fixed_input (q : Fixed F v) : Fixed F (fun j => input (v j)) := (fixed_page q).snd.fst

theorem fixed_size (q : Fixed F v) : Fixed F (fun j => size (v j)) := (fixed_page q).fst.fst

theorem fixed_sheet (q : Fixed F v) : Fixed F (fun j => sheet (v j)) :=
  (fixed_page q).snd.snd.snd.fst

theorem fixed_read (q : Fixed F v) (p : Fixed F i) :
    Fixed F (fun j => read (v j) (i j)) :=
  (p.lt (fixed_size q)).by_test (q.snd.get p) (.lit 0)

theorem fixed_child : Fixed F (fun j : Argument F × ℕ => child j.1 j.2) := by
  have y := Fixed.var (F:=F) (X:=Argument F × ℕ)
  have w := (fixed_page y.fst).snd.snd.snd.snd.snd
  exact y.fst.fst.fst.pair ((w.get y.snd).pair y.fst.fst.snd.snd)

theorem fixed_axis : Fixed F (fun j : ((Argument F × Panel.Reply) × Bool) × ℕ =>
    axis j.1.1.1 j.1.1.2 j.1.2 j.2) := by
  have m := Fixed.var (F:=F) (X:=((Argument F × Panel.Reply) × Bool) × ℕ)
  have a := m.fst.fst.fst
  have b := m.fst.fst.snd
  have u := ((fixed_page a).snd.snd.snd.snd.fst.get m.snd)
  have q := (fixed_sheet a).snd.get m.snd
  have e := (u.fst.eq (.num 1)).by_test (b.snd.fst.get u.snd)
    ((u.fst.eq (.num 2)).by_test (b.snd.snd.get u.snd) q.fst.fst)
  have y := (m.snd.eq ((fixed_size a).inc (.num 1))).by_test m.fst.snd q.fst.snd.fst
  exact (e.pair (y.pair q.fst.snd.snd)).pair q.snd

theorem fixed_update : Fixed F (fun j : Argument F × Bool × Grid F =>
    update j.1 j.2.1 j.2.2) := by
  have u := Fixed.var (F:=F) (X:=Argument F × Bool × Grid F)
  have a := fixed_input u.fst
  have b := a.snd.snd.snd.snd
  exact a.fst.pair (a.snd.fst.pair (a.snd.snd.fst.pair
    (u.snd.snd.pair (b.fst.pair (b.snd.fst.pair
      (b.snd.snd.put (.num 1) (u.snd.fst.pair (.num 0))))))))

def empty : Branch.Blank F (Book F) :=
  let n := Branch.Blank.nat (F:=F)
  let b := Branch.Blank.bit (F:=F)
  let z : Branch.Blank F ℤ := ⟨0,Fixed.int 0⟩
  let m : Branch.Blank F (Heavy F) :=
    (n.pair n).pair ((n.pair n).pair ((n.pair (n.pair n)).pair
      (Branch.Blank.nil.mem.mem.pair ((n.pair (b.pair n)).mem.pair
        (n.mem.pair (b.pair n).mem)))))
  let y := (b.pair (b.pair b)).pair (n.pair (z.pair (b.pair n)))
  ((n.pair (n.pair b)).pair (m.pair ((n.mem.pair n.mem).pair
    ((n.pair y.mem).pair ((n.pair n).mem.pair (b.pair (n.pair n)).mem))))).mem

end

/-! Charge the new test row, test column, and every selector and pointer update separately. Matrix handles are already in the page directory, including the two precomputed strips. -/
section
variable {I : Type*} {T : I → ℝ}

section

structure Space (a : Argument F) (t : ℝ) : Prop where
  one : 1 ≤ t
  dim : (size a:ℝ) ≤ t
  slots : ((sheet a).1:ℝ) ≤ t
  rows : (((input a).c+(input a).a:ℕ):ℝ) ≤ t
  cols : (((input a).d+(input a).b:ℕ):ℝ) ≤ t

variable (q : I → Argument F) (g : ∀ i, Space (q i) (T i))
include g

theorem paid_side : Paid F q (fun i => testRow (q i)) T := by
  have h : Budget T := fun i => (g i).one
  have a := Fixed.var (F:=F) (X:=Argument F)
  have b := Fixed.var (F:=F) (X:=Argument F × ℕ)
  have j := (fixed_size a).argmax (b.fst.snd.get b.snd).isZero.neg (.int 0)
    q h (fun i => (g i).dim)
  exact (Paid.input.pair j).thenFixed
    ((fixed_sheet b.fst).snd.get b.snd).fst.snd.fst.neg h

theorem paid_row : Paid F q (fun i => withRow (q i)) T := by
  have h : Budget T := fun i => (g i).one
  have a := Fixed.var (F:=F) (X:=Argument F)
  have b := Fixed.var (F:=F) (X:=Argument F × ℕ)
  have m := fixed_input a
  have k := (fixed_page b.fst).snd.snd.fst.snd.get b.snd
  have j := (m.snd.fst.snd.inc m.fst.snd).payTab (.lit 0) (fixed_read b.fst k)
    q h (fun i => (g i).cols)
  have y := Fixed.var (F:=F) (X:=Argument F × Mem F)
  exact (Paid.input.pair j).thenFixed
    ((fixed_input y.fst).snd.snd.snd.fst.put (.num 0) y.snd) h

theorem paid_col : Paid F q (fun i => withCol (q i)) T := by
  have h : Budget T := fun i => (g i).one
  have a := Fixed.var (F:=F) (X:=Argument F)
  have b := Fixed.var (F:=F) (X:=Argument F × ℕ)
  have m := fixed_input a
  have k := (fixed_page b.fst).snd.snd.fst.fst.get b.snd
  have row := (fixed_input b.fst).snd.snd.snd.fst.get b.snd
  exact (m.snd.fst.fst.inc m.fst.fst).payTab (Fixed.lit 0).empty
    (row.put (.num 0) ((Fixed.lit 0).sub (fixed_read b.fst k))) q h (fun i => (g i).rows)

theorem paid_heavy : Paid F q (fun i => heavy (q i)) T := by
  have h : Budget T := fun i => (g i).one
  have y := Fixed.var (F:=F) (X:=Argument F × Bool × Grid F × Grid F)
  have w := (fixed_page y.fst).fst.snd.snd.branch
    (fixed_input y.fst).snd.snd.snd.fst
    (y.snd.fst.branch y.snd.snd.fst y.snd.snd.snd)
  exact (Paid.input.pair ((paid_side q g).pair ((paid_row q g).pair (paid_col q g)))).thenFixed
    ((y.fst.pair (y.snd.fst.pair w)).seq fixed_update) h

end

/-! Charge the computation of the real page delivered to the substitution solver, after the virtual search. Private child names are copied as constant-sized pointer records. -/
section
variable (q : I → Argument F) (g : ∀ i, Space (q i) (T i))

include g

theorem paid_data (v : I → Panel.Reply) : Paid F (fun i => (q i,v i))
    (fun i => data (q i) (v i)) T := by
  have h : Budget T := fun i => (g i).one
  have t := Paid.input (F:=F) (a:=fun i => (q i,v i)) (T:=T)
  have a := Fixed.var (F:=F) (X:=Argument F)
  have y := Fixed.var (F:=F) (X:=(Argument F × Panel.Reply) × Bool)
  have m := (fixed_page a).fst
  have l := t.fst.seq ((fixed_size a).payTab a.fst fixed_child q h (fun i => (g i).dim))
  have p := t.fst.seq (m.paid q h)
  have u := (t.fst.seq (paid_heavy q g)).snd.snd.snd.fst
  have z := fixed_sheet y.fst.fst
  have e := t.pair (t.fst.seq (paid_side q g))
  let input := fun i => ((q i,v i),testRow (q i))
  have f := e.seq ((z.fst.paid input h).pair
    (z.fst.payTab (z.snd.get (.num 0)) fixed_axis input h (fun i => (g i).slots)))
  exact f.pair (u.pair (l.pair (p.fst.pair p.snd.fst)))

omit g in
theorem space (e : 0 < δ) (z : Region)
    (w : Prefix z.a z.c z.d z.N (heavy a))
    (l : size a ≤ z.N) (d : (sheet a).1 ≤ z.N+2) : Space a (z.own δ) := by
  have t := z.shape
  obtain ⟨r,b,u,c⟩ := w
  change (input a).a ≤ z.a at r
  change (input a).b ≤ z.N at b
  change (input a).c ≤ z.c+3 at u
  change (input a).d ≤ z.d+3 at c
  have h : (areaAt z.a z.c z.d z.N:ℝ) ≤ z.cost δ := (cover e z.localBox).2.1
  have k : z.N ≤ areaAt z.a z.c z.d z.N := by unfold areaAt;nlinarith
  have p (n : ℕ) (s : n ≤ 5*z.N) : (n:ℝ) ≤ z.own δ := by
    have m : (n:ℝ) ≤ 5*(areaAt z.a z.c z.d z.N:ℝ) := by
      exact_mod_cast (show n ≤ 5*areaAt z.a z.c z.d z.N by omega)
    unfold Region.own
    linarith only [m,h,z.pos e]
  obtain ⟨_,_,_,_,_⟩ := t
  exact ⟨z.own_pos e,p _ (by omega),p _ (by omega),p _ (by omega),p _ (by omega)⟩

end

end

end Book

end NR53.Recovery
