import NR15.Root.Diary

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

variable (d₀ : Diary X D history 0 0 x J w L A₀ U₀ r₀)
include d₀

theorem Diary.tick (m : i < J.length) :
    Extends (A₀ i) (A₀ (i+1)) ∧ r₀ (i+1) = r₀ i + (U₀ i).length ∧
      (history i).1 = (((A₀ i).free,r₀ i),((A₀ (i+1)).free,r₀ i+(U₀ i).length)) := by
  have e : J = J.take i ++ (J[i].1,J[i].2)::J.drop (i+1) := by
    rw [Prod.mk.eta,← List.drop_eq_getElem_cons m,List.take_append_drop]
  obtain ⟨P,H,_,p,t,_,_,g,h⟩ := d₀.part _ _ _ _ e
  rw [List.length_take,min_eq_left m.le] at p t g h
  rw [zero_add] at h
  exact ⟨(t.test.feed p.done).ext,g,h.1⟩

theorem Diary.before (a : i ≤ j) (b : j ≤ J.length) :
    Extends (A₀ i) (A₀ j) ∧ r₀ i ≤ r₀ j := by
  induction j, a using Nat.le_induction with
  | base => exact ⟨.refl _,le_rfl⟩
  | succ j _ ih =>
    obtain ⟨u,v⟩ := ih (by omega)
    obtain ⟨l,p,_⟩ := d₀.tick (i:=j) b
    exact ⟨u.trans l,by omega⟩

end NR15.Root.Loom
