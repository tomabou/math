import NR15.Root.Plans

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

theorem round_ok (g : Good X x)
    (p : Active n X D σ h x α a₀'.1 c) (m : Shown D x mask)
    (t : Tasked X D σ h n x i j x₁ L)
    (a : Easy X D σ x i) (b : Easy X D σ x j) (u : x₁.free ≤ n) (e : order k = (i,j)) :
    ∃ β s d l, Includes α β ∧
      (round F).Runs ((((n,mask),order),k),a₀') s l ∧
      Active n X D σ h x₁ β s.1 d ∧ More a₀'.1.2.2 s.1.2.2 (raises {i} L) ∧
      l + allowance h σ x₁ d ≤ allowance h σ x c + 2*rate h σ ∧
      (∀ r < k, s.2 r = a₀'.2 r) ∧ entry X x x₁ i j a₀'.1.2.2.1 L.length (s.2 k) := by
  obtain ⟨β,s,d,l,v,r,q,w,z⟩ :=
    (p.reply m g t.test t.recurse (a.warm g) (b.warm g) u
      (a₁:=i) (a₂:=j) (.inl ⟨rfl,rfl⟩)).done
  let arg : Data F := ((((n,mask),order),k),a₀')
  have eq : report arg = vs n mask i j a₀'.1 := by simp [arg,report,vs,e]
  refine ⟨β,save (arg,s),d,l+rate h σ,v,
    ⟨(arg,s),⟨rfl,?_⟩,rfl,?_⟩,q,w,?_,fun r t => store_other _ _ t.ne,?_⟩
  · change (compete F).Runs (report arg) s _
    rw [eq]; exact (compete F).mono r (by omega)
  · change height a₀'.1.1+1 ≤ _
    rw [p.stock.height]; exact (lead_fee _ 0 _).trans (Nat.le_add_left ..)
  · omega
  simp only [save,eq]
  change entry X x x₁ i j _ L.length (store _ k _ k)
  rw [store_same]
  exact file_ok p q g (t.test.feed g) m w

theorem Series.course (z : Series X D history k b₁ x J x₁ L) : Course X D x J x₁ L := by
  induction z with
  | nil g w => exact .endAt g w
  | step g w a _ _ ih => exact .step g w a.toAdvanced ih

theorem Series.cut (z : Series X D history k b₁ x (J₁++J₂) x₂ L) :
    ∃ y M H, Series X D history k b₁ x J₁ y M ∧
      Series X D history (k+J₁.length) (b₁+M.length) y J₂ x₂ H ∧ L = M ++ H := by
  induction J₁ generalizing x L k b₁ with
  | nil => exact ⟨_,_,_,.nil z.course.start.1 z.course.start.2,z,rfl⟩
  | cons u J ih =>
    rw [List.cons_append] at z
    cases z with
    | @step _ _ _ y _ i j _ M _ g w a e t =>
      obtain ⟨z,M',H,s,p,rfl⟩ := ih t
      refine ⟨_,_,_,.step g w a e s,?_,(List.append_assoc ..).symm⟩
      rw [List.length_append,length_raise,List.length_cons,
        show k+(J.length+1) = k+1+J.length by omega,← add_assoc b₁]
      exact p

end NR15.Root.Index
