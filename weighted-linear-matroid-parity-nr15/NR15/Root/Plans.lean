import NR15.Root.TicketBook

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Index
open NR53 NR15.DP NR15.Run Finset Flag.Symbol

variable {F : Type} [Field F] [DecidableEq F] {M N X Y D S T V : Finset ℕ}
  {i j k l n p q h : ℕ} {u v w : ℕ → ℕ} {a b d : Clan}

variable {g : Door} {W : Window}

variable  {book : Book} {c : ℕ} 


variable {α β γ : World} {Z Z' : Finset ℕ} {r : Bag} {o : Info} {f : Vault}

variable {σ : Schema} {y y₁ y₂ : Device F} {a₀ b₀ : Col F} {ρ : F} {δ : Bool}

variable {A : Columns F} {links : Mem ℕ} {mark : DNS.Book} {P Q : Finset ℕ}

open Flag.Symbol.Sheet
variable {x x₀ x₁ x₂ : Sheet F} {L M₀ H₀ : Log F} {t : Tag F} {e : Hint F}

variable {r₀ r₁ r₂ : Stock F}

variable {z : Twins F} {pred : ℕ → Prop} {out : ℕ → Finset ℕ}

variable {voice : Voice F} {u₀ u₁ u₂ : Plot F}

variable {stack : Stack} {cmd : Op}

variable {c₀ c₁ c₂ : Core F} {b₀' b₁ b₂ : ℕ}

variable {a₁ a₂ m m₁ m₂ d₀ d₁ d₂ b₃ : ℕ} {book₀ book₁ : DNS.Book} {u₃ : Plot F}

variable {mask : Mem Bool} {v₀ : ℕ}

open NR15.Root.Flag
variable {J J₁ J₂ : Net.Plan}

variable {a₀' a₁' a₂' : Archive F} {history : Mem Receipt} {order : Mem (ℕ × ℕ)}

inductive Roster (X D : Finset ℕ) (σ : Schema) (h n : ℕ) :
    Sheet F → Net.Plan → Sheet F → Log F → Prop where
  | nil {x : Sheet F} (g : Good X x) (b : x.live ⊆ D) : Roster X D σ h n x [] x []
  | step {x y z : Sheet F} {i j : ℕ} {J : Net.Plan} {L M : Log F}
      (g : Good X x) (b : x.live ⊆ D) (a : Tasked X D σ h n x i j y L)
      (t : Roster X D σ h n y J z M) :
      Roster X D σ h n x ((i,j)::J) z (raises {i} L ++ M)

theorem roster (g : Good X x) (m : Named x D J) (b : x.live ⊆ D) :
    ∃ y L, Roster X D σ h n x J y L := by
  induction J generalizing x with
  | nil => exact ⟨_,_,.nil g b⟩
  | cons u J ih =>
    obtain ⟨a,d⟩ := m _ List.mem_cons_self
    obtain ⟨y,L,v⟩ := tasked (σ:=σ) (h:=h) (n:=n) g a d
    have p := v.test.feed g
    have t := union_subset_union p.ext.sub (Subset.refl D)
    obtain ⟨z,M,q⟩ := ih p.good (fun e s => (m e (.tail _ s)).imp
      (fun a => t a) (fun d => t d)) (p.ext.live.trans b)
    exact ⟨z,_,.step g b v q⟩

theorem Roster.course (t : Roster X D σ h n x J x₁ L) : Course X D x J x₁ L := by
  induction t with
  | nil g b => exact .endAt g b
  | step g b v _ ih => exact .step g b v.toAdvanced ih

def Easy (X D : Finset ℕ) (σ : Schema) (x : Sheet F) (i : ℕ) :=
  i < x.free ∧ (i ∈ x.named → Hot X D σ (x.cols i) ∧
    ∀ l ∈ x.lead, l ≤ i → Hot X D σ (x.cols l))

def Docket (X D : Finset ℕ) (σ : Schema) (x : Sheet F) (J : Net.Plan) :=
  ∀ v ∈ J, Easy X D σ x v.1 ∧ Easy X D σ x v.2

theorem Easy.warm (g : Good X x) (p : Easy X D σ x i) : Warm X D σ x i :=
  fun m => ⟨(p.2 m).1,(p.2 m).2 _ (g.2.self_mem m) (g.all _)⟩

theorem Easy.after (p : Easy X D σ x i) (g : Good X x) (z : Grows X x x₁)
    (e : x₁.lead ⊆ x.lead) : Easy X D σ x₁ i := by
  refine ⟨p.1.trans_le z.ext.later,fun m => ?_⟩
  have v := ((z.count _).mp m).resolve_right (fun d => p.1.not_ge d.1)
  rw [z.ext.values _ v]
  refine ⟨(p.2 v).1,fun l d u => ?_⟩
  rw [z.ext.values _ (g.2.leaders_iff.mp (e d)).1]
  exact (p.2 v).2 l (e d) u

inductive Series (X D : Finset ℕ) (history : Mem Receipt) :
    ℕ → ℕ → Sheet F → Net.Plan → Sheet F → Log F → Prop where
  | nil {k b : ℕ} {x : Sheet F} (g : Good X x) (w : x.live ⊆ D) :
      Series X D history k b x [] x []
  | step {k b : ℕ} {x y z : Sheet F} {i j : ℕ} {J : Net.Plan} {L M : Log F}
      (g : Good X x) (w : x.live ⊆ D) (a : Charged X D x i j y L)
      (e : entry X x y i j b L.length (history k))
      (t : Series X D history (k+1) (b+L.length) y J z M) :
      Series X D history k b x ((i,j)::J) z (raises {i} L ++ M)

def Presents (order : Mem (ℕ × ℕ)) (k : ℕ) (J : Net.Plan) :=
  ∀ i, (u : i < J.length) → order (k+i) = J[i]

theorem Presents.take (e : Presents order k ((i,j)::J)) :
    order k = (i,j) ∧ Presents order (k+1) J := by
  refine ⟨e 0 (by simp),fun q u => ?_⟩
  rw [show k+1+q=k+(q+1) by omega]
  exact e _ (by simpa using u)

end NR15.Root.Index
