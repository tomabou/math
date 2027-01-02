import NR15.Flag.Oracle

/-! Read the weighted result and its physical recovery time directly
on the packing command. The solver reads no proof-only data. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Oracle
open NR53 NR53.Rack NR53.Ordinary NR53.Recovery NR53.Recovery.Extract
open NR53.Recovery.Book NR53.Substitute.Pool NR53.Packing
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}

def rack (c : Command F) := (dispatch c).1
def passed (c : Command F) := solve c.2.2.2.2.2 (rack c)
def keys (c : Command F) := (makeJob c).1
def packets (c : Command F) := (makeJob c).2.1
def reply (d : 0 < δ) (c : Command F) := output d (keys c) (packets c) (passed c)
def gain (c : Command F) := (rack c).profit (passed c)
def descends (d : 0 < δ) (c : Command F) :=
  ((code F d).run (packets c,passed c)).2

theorem decoded {c : Command F} {h : ℕ} {z : Region}
    {E : Mat F c.2.2.1.1 c.2.1.1.2} {w : Fin c.2.1.1.2 → ℤ} {P : NR53.Prices c.2.2.1.1 h}
    (d : 0 < δ) (g : Packing.Sound.{1} c z E w P) (p : 0 < (rack c).r) :
    Correct E w P c.2.2.1.2.1 (reply d c) c.2.2.2.2.2 (gain c) ∧
      (descends d c:ℝ) ≤ factor F d * target δ z.m z.N := by
  obtain ⟨U,H,_,D,R,S,j,b,π,σ,A,Q,e,B,show₀,price,row,pr,asgn,hf,hb⟩ := g
  obtain ⟨o⟩ := j.numbered c.1.2.2.1
  obtain ⟨q,hq,hz⟩ := j.assignment asgn c.1.2.2.1
  have hw := Ready.plan show₀ o price row pr hb
  exact exact_result (x:=rack c) (b:=(base c.1).packet c.1.2.2.1 c.2.1)
    (U:=U) (H:=H) (N:=c.1.1.1) (D:=D) (R:=R) (S:=S) (o:=j.fan) (a:=j.rack o)
    (π:=π) (σ:=σ) (A:=A) (Q:=Q) (cost:=e) (m:=c.2.2.1.1) (h:=h)
    (P:=P) (E:=E) (w:=w) (s:=c.2.2.1.2.1) (u:=b)
    (f:=relabel (base c.1) (compact c.1).k c.2.2.1.1 c.2.2.1.2.2) (q:=q)
    d c.2.2.2.2.2 hw hf hq hz p

section
variable {r p e : ℕ} {A : Mat F r p} {c : Fin p → ℤ} {P : NR53.Prices r e}
  {s u : Answer} {all : Bool} {g : ℕ}

theorem Correct.count (v : Correct A c P s u all g) : 2*g ≤ (chosen r s.2).card :=
  (Nat.le_add_left _ _).trans_eq v.2.1
theorem Correct.tied (v : Correct A c P s u all g) :
    Tight A c P (chosen p s.1) (chosen r s.2) (chosen p u.1) (chosen r u.2) := v.1
theorem Correct.shrink (v : Correct A c P s u all g) (b : 0 < g) :
    (chosen r u.2).card < (chosen r s.2).card := by have := v.2.1;omega
theorem Correct.done (v : Correct A c P s u all g) (b : g = 0 ∨ all = true) :
    MaxTie A c P (chosen p s.1) (chosen r s.2) (chosen p u.1) (chosen r u.2) :=
  v.2.2.resolve_right fun h => b.elim (Nat.ne_of_gt h.2) (fun t => Bool.noConfusion (t.symm.trans h.1))
theorem Correct.idle (v : Correct A c P s u all g) (b : g = 0) :
    Exhausted A c P (chosen p s.1) (chosen r s.2) := by
  intro K T h
  have n := v.2.1
  have m := (v.done (.inl b)).2 K T h
  exact Finset.eq_of_subset_of_card_le h.sub (by omega)

end
end NR15.Flag.Oracle

