import NR15.Root.SelectAim

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


namespace Symbol
open NR15.DP Finset
variable {V R X Y P Q U₀ N : Finset ℕ}
    {A B : Columns F} {a b c d : Col F} {i j k n : ℕ} {r : F}

variable {u v w : ℕ → ℕ}

variable {L M : Log F} {t : Tag F} {e : Hint F} {S₀ : Option (Finset ℕ)}

variable {Z Z' Z₀ : Finset ℕ} {p : ℕ → Prop} {out : ℕ → Finset ℕ}

variable {H₀ : Log F} {D₀ W : Finset ℕ} {l : ℕ}

namespace Sheet
variable {x y z x₀ x₁ x₂ : Sheet F}

abbrev Property (F : Type) [Field F] := Sheet F → ℕ → ℕ → Sheet F → Log F → Prop

structure Induction (X : Finset ℕ) (E : Property F) : Prop where
  swap : ∀ {x y : Sheet F} {i j L}, E x i j y L → E x j i y L
  leaf : ∀ {x : Sheet F} {i j P Q r Z L}, Appeal X x i j P Q →
    Silent X x.cols (lo x j) (residue X x i j r) (tag x i j r) x.live Z L →
    E x i j (mergeAt x i j Z) (raises (Q ∪ P) L)
  straight : ∀ {x y z : Sheet F} {i j P Q k Z L M H}, Appeal X x i j P Q →
    Loud X x.cols (hi X x i j) (lo x j) k x.live Z L →
    Call X (x.shrink Z) k (x.link j) k y M → E (x.shrink Z) k (x.link j) y M →
    Call X y (x.link i) (x.link j) k z H → E y (x.link i) (x.link j) z H →
    E x i j z (raises (Q ∪ P) (forkLog k L M H))
  shift : ∀ {x y z : Sheet F} {i j P Q r k Z L M H}, Appeal X x i j P Q →
    Loud X x.cols (lo x j) (residue X x i j r) k x.live Z L →
    Call X (x.loan i j k r Z) k x.free k y M → E (x.loan i j k r Z) k x.free y M →
    Call X y (x.link j) x.free k z H → E y (x.link j) x.free z H →
    E x i j (z.join (x.link i) (z.link (x.link j))) (raises (Q ∪ P) (forkLog k L M H))

def Smaller (X : Finset ℕ) (E : Property F) (n : ℕ) :=
  ∀ {x : Sheet F} {i j : ℕ}, Good X x → i ∈ x.named → j ∈ x.named → x.link j < x.link i →
    Below X x.cols x.link (x.link i) (x.link j) n →
    ∃ y L, Call X x i j n y L ∧ E x i j y L

variable {E : Property F} (w₀ : Induction X E)
include w₀

theorem Induction.both (u : Smaller X E n) (g : Good X x) (m : i ∈ x.named) (v : j ∈ x.named)
    (e : x.link i ≠ x.link j) (p : Below X x.cols x.link (x.link i) (x.link j) n)
    (q : Below X x.cols x.link (x.link j) (x.link i) n) :
    ∃ y L, Call X x i j n y L ∧ E x i j y L := by
  rcases e.lt_or_gt with t|t
  · obtain ⟨_,_,a,b⟩ := u g v m t q
    exact ⟨_,_,a.swap,w₀.swap b⟩
  exact u g m v t p

theorem Induction.start (p : Appeal X x i j P Q)
    (b : Below X x.cols x.link (x.link i) (x.link j) n)
    (s : Loud X x.cols (hi X x i j) (lo x j) k x.live Z L)
    (ih : ∀ m < n, Smaller X E m) :
    ∃ y L, Call X x i j n y L ∧ E x i j y L := by
  have t := b.shrink (s.aim.touched s.present) (.inr s.aim.top.2.1)
  obtain ⟨g,m,e,u,l,v⟩ := p.straight_start s
  have eq := p.rightmost.fixed
  obtain ⟨y,M,q,h⟩ := w₀.both (ih k t) g m p.early
    (show x.link k ≠ x.link (x.link j) from by rwa [eq])
    (by change Below X x.cols x.link (x.link k) (x.link (x.link j)) k; rwa [eq])
    (by change Below X x.cols x.link (x.link (x.link j)) (x.link k) k; rwa [eq])
  obtain ⟨g',a,f,r⟩ := p.straight_next s q
  obtain ⟨z,H,d,w⟩ := ih k t g' (q.ext.sub p.late) (q.ext.sub p.early)
    (by rw [a]; exact f.trans_lt u) (by rwa [a])
  exact ⟨_,_,p.straight s q d t,w₀.straight p s q h d w⟩

theorem Induction.borrow (p : Appeal X x i j P Q)
    (b : Below X x.cols x.link (x.link i) (x.link j) n)
    (s : Loud X x.cols (lo x j) (residue X x i j r) k x.live Z L)
    (ih : ∀ m < n, Smaller X E m) :
    ∃ y L, Call X x i j n y L ∧ E x i j y L := by
  have t := b.shrink (p.touch s) (.inl s.aim.top.2.1)
  obtain ⟨m,o,u,v⟩ := p.loan_start s
  have eq : (x.loan i j k r Z).link x.free = x.free := p.good.1.untouched _ p.good.1.new
  have a : x.free ∈ (x.loan i j k r Z).named := mem_insert_self ..
  have f := p.loan_ext s
  obtain ⟨y,M,q,h⟩ := ih k t (p.loan_ok s) a (f.sub m)
    (by rw [eq]; exact u) (by rw [eq]; exact v)
  have q := q.swap
  obtain ⟨g',a',l,r'⟩ := p.loan_next s q
  obtain ⟨z,H,d,w⟩ := ih k t g' (q.ext.sub (f.sub p.early)) (q.ext.sub a)
    (by rw [a']; exact l.trans_lt o) (by rwa [a'])
  exact ⟨_,_,p.shift s q d t,w₀.shift p s q (w₀.swap h) d w⟩

theorem Induction.run (n : ℕ) : Smaller X E n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x i j g m v e b
    obtain ⟨P,Q,p⟩ := g.appeal m v e
    rcases p.select with ⟨_,_,_,s⟩|⟨k,Z,L,s|⟨r,s⟩⟩
    · exact ⟨_,_,p.leaf s n,w₀.leaf p s⟩
    · exact w₀.start p b s ih
    exact w₀.borrow p b s ih

theorem Induction.any (g : Good X x) (m : i ∈ x.named) (v : j ∈ x.named)
    (e : x.link i ≠ x.link j) :
    ∃ y L, Call X x i j x.free y L ∧ E x i j y L := by
  have h (l) (t : l ∈ X) := g.1.early l (g.1.via t)
  exact w₀.both (w₀.run x.free) g m v e
    (fun _ t u => False.elim ((h _ t).not_ge u))
    (fun _ t u => False.elim ((h _ t).not_ge u))

end Sheet
end Symbol
end NR15.Root.Flag
