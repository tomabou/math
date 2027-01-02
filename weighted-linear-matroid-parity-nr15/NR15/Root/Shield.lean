import NR15.Root.Earlier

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


variable {L M : Log F} {t : Tag F} {e : Hint F} {S₀ : Option (Finset ℕ)}

variable {Z Z' Z₀ : Finset ℕ} {p : ℕ → Prop} {out : ℕ → Finset ℕ}

variable {H₀ : Log F} {D₀ W : Finset ℕ} {l : ℕ}

namespace Sheet
variable {x y z x₀ x₁ x₂ : Sheet F}

variable {D : Finset ℕ}

variable {J : Net.Plan} {η : ℕ → Finset I}

variable {v₀ : ℕ → I → F} {g₀ : I → F}

variable {a₀ b₀ : ℕ} {θ : ℕ → F}

variable (h₀ : Appeal X x i j P Q)
include h₀

theorem Appeal.straight_early (s : Loud X x.cols (hi X x i j) (lo x j) k x.live Z L) :
    Earlier X (x.shrink Z) k (x.link j) k := by
  obtain ⟨_,_,_,_,u,v⟩ := h₀.straight_start s
  rw [Earlier,show (x.shrink Z).link = x.link from rfl,h₀.rightmost.fixed]
  exact Earlier.both (x:=x) u v

theorem Appeal.muted_straight
    (s : Loud X x.cols (hi X x i j) (lo x j) k x.live Z L)
    (p₁ : Call X (x.shrink Z) k (x.link j) k y M)
    (v : Shield X (x.shrink Z) k (x.link j) y M)
    (p₂ : Call X y (x.link i) (x.link j) k z H₀)
    (w : Shield X y (x.link i) (x.link j) z H₀) :
    Muted X x i j z (raises (Q ∪ P) (forkLog k L M H₀)) := by
  intro n u θ t b
  obtain ⟨_,_,_,_,g⟩ := s.log
  obtain ⟨_,m,_,a,_,_⟩ := h₀.straight_start s
  obtain ⟨d,f,e,j₂⟩ := h₀.straight_next s p₁
  have q := ((Earlier.of_lt h₀.order).mp u).shrink (s.aim.touched s.present)
    (.inr s.aim.top.2.1)
  have e' : Earlier X y (x.link i) (x.link j) k := by
    rw [Earlier.of_lt (by rw [f]; exact e.trans_lt a),f]
    exact j₂
  have d₁ : Quiet (x.shrink Z) k (x.link j) k θ := by
    exact ⟨fun _ m => t.dedicated _ (g.sub m),fun _ m h => t.leaders _ m (h.trans q),
      t.leaders _ (h₀.good.2.self_mem m) ((h₀.good.all _).trans_lt q),
      by change θ (x.link (x.link j)) = 0; rw [h₀.rightmost.fixed]; exact t.right⟩
  have d₂ : Quiet y (x.link i) (x.link j) k θ := by
    exact ⟨fun _ m => t.dedicated _ (g.sub (p₁.ext.live m)),
      fun _ m h => t.leaders _ (v.1.weak m) (h.trans q),by rw [f]; exact t.left,
      t.leaders _ (v.1.weak (d.2.self_mem (p₁.ext.sub h₀.early))) (e.trans_lt q)⟩
  exact ((Stops.sweep g t.dedicated).add
    (((v.2 k (h₀.straight_early s) θ d₁ (b.prefix p₂.ext)).raise {k}).add
      (w.2 k e' θ d₂ (b.suffix ((shrink_ext g.sub).trans p₁.ext))))).raise _

theorem Appeal.muted_shift
    (s : Loud X x.cols (lo x j) (residue X x i j r) k x.live Z L)
    (p₁ : Call X (x.loan i j k r Z) k x.free k y M)
    (v : Shield X (x.loan i j k r Z) k x.free y M)
    (p₂ : Call X y (x.link j) x.free k z H₀)
    (w : Shield X y (x.link j) x.free z H₀) :
    Muted X x i j (z.join (x.link i) (z.link (x.link j)))
      (raises (Q ∪ P) (forkLog k L M H₀)) := by
  intro n u θ t b
  obtain ⟨_,_,_,_,g⟩ := s.log
  obtain ⟨d,f,e,j₂⟩ := h₀.loan_next s p₁
  have q := ((Earlier.of_lt h₀.order).mp u).shrink (h₀.touch s) (.inl s.aim.top.2.1)
  have a := h₀.loan_loss s v.1
  have e' : Earlier X y (x.link j) x.free k := by
    rw [Earlier.of_lt (by rw [f]; exact e.trans_lt (h₀.before s)),f]
    exact j₂
  have b' : Listens x z θ := b
  have b₁ := b'.prefix p₂.ext
  have d₁ := h₀.loan_quiet s (b₁.prefix p₁.ext) t q
  have d₂ : Quiet y (x.link j) x.free k θ := by
    exact ⟨fun _ m => t.dedicated _ (g.sub (p₁.ext.live m)),
      fun _ m h => t.leaders _ (a m) (h.trans q),by rw [f]; exact t.right,
      t.leaders _ (a (d.2.self_mem (p₁.ext.sub (mem_insert_self ..)))) (e.trans_lt q)⟩
  exact ((Stops.sweep g t.dedicated).add
    (((v.2 k (h₀.loan_early s) θ d₁ (b₁.suffix (h₀.loan_ext s))).raise {k}).add
      (w.2 k e' θ d₂ (b'.suffix ((h₀.loan_ext s).trans p₁.ext))))).raise _

omit h₀ in
theorem shield (X : Finset ℕ) : Induction X (Shield (F:=F) X) := by
  constructor
  · intro x y i j L p
    exact ⟨(erases X).swap p.1,fun n t θ u => p.2 n t.swap θ u.swap⟩
  · intro x i j P Q r Z L a s
    refine ⟨(erases X).leaf a s,?_⟩
    intro _ _ θ u _
    obtain ⟨_,_,_,w,rfl⟩ := s.log
    refine ((Stops.sweep w u.dedicated).add ?_).raise _
    simp [Stops,route,tag,u.left,u.right]
  · intro x y z i j P Q k Z L M H a s p₁ v p₂ w
    exact ⟨(erases X).straight a s p₁ v.1 p₂ w.1,a.muted_straight s p₁ v p₂ w⟩
  intro x y z i j P Q r k Z L M H a s p₁ v p₂ w
  exact ⟨(erases X).shift a s p₁ v.1 p₂ w.1,a.muted_shift s p₁ v p₂ w⟩

end Sheet
end Symbol
end NR15.Root.Flag
