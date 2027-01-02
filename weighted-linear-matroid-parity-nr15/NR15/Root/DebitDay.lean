import NR15.Root.DebitPath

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

variable {G₀ : Finset I} {e₀ : I → ℕ} {o₀ : Mem ℕ} {k₁ : I}
    {W : Sequence I F} {r₁ : Mem ℕ} {L₀ : Grid F}

variable {H₀ : Mem (Wires.Principal F)} {Z₀ : Wires.Flagged F}
    {q₀ : I → I → F} {z₁ : Wires.Formula F}

open DNS DNS.RangeCheck
variable {g₁ : DNS.Stack} {E₀ : Mem DNS.Stack}

variable {u₀ : Wires.Principal F} {q₁ : I → F}
open NR15.Flag.Ordered.TF (Priority)

variable (d₀ : Diary X D history 0 0 x J w L A₀ U₀ r₀)

def tax (X : Finset ℕ) (G : Finset I) (x : Sheet F) (p : ℕ) (u : Bool) :=
  if G = ∅ then 0 else fund X x p u
def loss (w : Sheet F) (L : Log F) (keep : Mem Bool) (i : ℕ) :=
  w.lights (chosen keep 0 (L.take i))

theorem loss_piece (g : Feed X D y i j z₀ M) (p : Extends z₀ w)
    (l : L = P₁ ++ (raises {i} M ++ Q₁)) (a₀ : a = P₁.length)
    (b₀ : b = a + M.length) :
    loss w L keep b = loss w L keep a + z₀.lights (chosen keep a M) := by
  have r : L.take b = P₁ ++ raises {i} M := by
    have h : b = (P₁ ++ raises {i} M).length := by simp [b₀,a₀]
    rw [h,l,← List.append_assoc,List.take_left]
  have t : L.take a = P₁ := by rw [a₀,l,List.take_left]
  rw [loss,loss,r,t,choose_append,zero_add,choose_raise,lights_append,lights_raise,
    a₀,p.lights (chosen_known g.declared _ _)]

include d₀
theorem Diary.charge (q : k < J.length) (keep : Mem Bool) :
    (A₀ (k+1)).free + (A₀ (k+1)).lead.card ≤ (A₀ k).free + (A₀ k).lead.card ∧
    (A₀ (k+1)).account + loss w L keep (r₀ (k+1)) ≤
      (A₀ k).account + loss w L keep (r₀ k) ∧
    ∀ p ∈ x.named, p < ceiling X → ∀ β, fund X (A₀ (k+1)) p β ≤ fund X (A₀ k) p β := by
  have e : J = J.take k ++ (J[k].1,J[k].2)::J.drop (k+1) := by
    rw [Prod.mk.eta,← List.drop_eq_getElem_cons q,List.take_append_drop]
  obtain ⟨P,H,l,p,t,u,a,b,_⟩ := d₀.part _ _ _ _ e
  rw [List.length_take,min_eq_left q.le] at p t u a b l
  have g := t.test.feed p.done
  refine ⟨by have := g.labels; omega,?_,?_⟩
  · rw [loss_piece g u.ext l (a.trans (zero_add _)) b]
    have := g.paid
    have := choose_lights keep (A₀ (k+1)) (r₀ k) (U₀ k)
    omega
  intro i m n
  exact (show Flux X (A₀ k) (A₀ (k+1)) i from
    ⟨p.done,g.good,g.ext,t.test.lead,p.ext.sub m,n⟩).le

end NR15.Root.Loom
