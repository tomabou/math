import NR15.Root.MeasureStamp

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Loom
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {X D R V S T : Finset ℕ} {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {x y w : Sheet F} {J : Net.Plan} {L M H : Log F} {t : Tag F}
    {v : ℕ → I → F} {g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {C C' : Wires.Code F} {o : Wires.Gate F} {mem : Mem F}

variable {P P' : Cable} {s s' : Program F}

variable {line : ℕ → Bool × ℤ} {shade : I → Bool × ℤ} {tags : Mem (Tag F)}

variable {keep : Mem Bool} {e : Hint F} {logs : Mem (Index.Message F)}

variable {B : Pack F} {z₀ y₀ : Sheet F} {θ ψ : ℕ → F} {J₁ J₂ : Net.Plan}
  {k₀ : I} {v₀ : Index.Receipt}

open NR15.Flag.Ordered.TF (Primary emitted priorSpan)
variable {K : Matrix I I F} {f : I → F} {owner : I → I} {ρ : I → ℕ} {heavy : I → Prop}
    {P₁ Q₁ : Log F} {τ : Tip F}

open NR53.Skew

variable {history : Mem Index.Receipt} {A₀ : ℕ → Sheet F} {U₀ : ℕ → Log F}
    {order : Mem (ℕ × ℕ)} {r₀ : ℕ → ℕ}

structure Diary (X D : Finset ℕ) (history : Mem Index.Receipt) (k b : ℕ)
    (x : Sheet F) (J : Net.Plan) (w : Sheet F) (L : Log F)
    (A : ℕ → Sheet F) (U : ℕ → Log F) (r : ℕ → ℕ) : Prop where
  first : A 0 = x
  last : A J.length = w
  begin : r 0 = b
  finish : r J.length = b+L.length
  part : ∀ J₁ i j J₂, J = J₁ ++ (i,j)::J₂ →
    ∃ P H, L = P ++ (raises {i} (U J₁.length) ++ H) ∧
      Course X D x J₁ (A J₁.length) P ∧
      Charged X D (A J₁.length) i j (A (J₁.length+1)) (U J₁.length) ∧
      Course X D (A (J₁.length+1)) J₂ w H ∧
      r J₁.length = b+P.length ∧
      r (J₁.length+1) = r J₁.length + (U J₁.length).length ∧
      Index.entry X (A J₁.length) (A (J₁.length+1)) i j (r J₁.length)
        (U J₁.length).length (history (k+J₁.length))

def cons {Z : Type} (x : Z) (f : ℕ → Z) : ℕ → Z
  | 0 => x
  | i+1 => f i

theorem diary (z : Index.Series X D history k b x J w L) :
    ∃ A U r, Diary X D history k b x J w L A U r := by
  induction z with
  | nil g d =>
    refine ⟨fun _ => _,fun _ => [],fun _ => _,rfl,rfl,rfl,rfl,?_⟩
    simp
  | @step k b x y w i j J M L g d t e s ih =>
    obtain ⟨A,U,r,p⟩ := ih
    refine ⟨cons x A,cons M U,cons b r,rfl,p.last,rfl,?_,?_⟩
    · simp only [List.length_cons,cons,p.finish,List.length_append,length_raise,add_assoc]
    intro J₁ i' j' J₂ u
    cases J₁ with
    | nil =>
      simp only [List.nil_append,List.cons.injEq,Prod.mk.injEq] at u
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := u
      simp only [List.length_nil,cons,p.first,p.begin,Nat.add_zero]
      exact ⟨[],L,rfl,.endAt g d,t,s.course,rfl,True.intro,e⟩
    | cons z J₁ =>
      simp only [List.cons_append,List.cons.injEq] at u
      obtain ⟨rfl,u⟩ := u
      obtain ⟨P,H,l,a,r',q,h,h',m⟩ := p.part _ _ _ _ u
      simp only [List.length_cons,cons]
      refine ⟨raises {i} M ++ P,H,by simp [l],.step g d t.toAdvanced a,r',q,?_,h',?_⟩
      · rw [h,List.length_append,length_raise,add_assoc]
      rw [show k+(J₁.length+1)=k+1+J₁.length by omega]
      exact m

end NR15.Root.Loom
