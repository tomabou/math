import Rank2.Large.Test
import Rank2.Index.Classify

/-! Deterministic first indices, including recording the outputs as
branch parameters. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Keys
open Matrix Run Code Polynomial Internal Local
variable {n d w u v h b m l r : ℕ} {K I J : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {P Q : ℕ[X]} {z : Fin d → K}
open Large Large.Flow
variable {A B : Wire} {x : A K} {t : K → ℕ}


theorem first_ok {f : I → Code A Flag} {p : I → Prop} [DecidablePred p]
    (hf : ∀ i, Tests (f i) t x (p i) w h) (l : List I) :
    Holds (Flow.seek f l) t x x (l.find? fun i => decide (p i))
      (l.length*(w+1)) h := by
  induction l with
  | nil => exact (ret_spec _ _ _).weaken (Nat.zero_le _) (Nat.zero_le _)
  | cons i l ih =>
    rw [Flow.seek,List.length_cons,Nat.succ_mul,List.find?_cons]
    by_cases he : p i
    · simp only [he,decide_true]
      exact (test_yes (q:=Flow.seek f l) ((hf i).yes he) (ret_spec _ _ _)).weaken (by omega) (by omega)
    · simp only [he,decide_false]
      exact (test_no (p:=ret (some i)) ((hf i).no he) ih).weaken (by omega) (by omega)

def tell (p : Code A Flag) : Flow A A Bool := test p (ret true) (ret false)

theorem tell_ok {p : Code A Flag} {e : Bool} (h₀ : Meets (p.run t x) e w h) :
    Holds (tell p) t x x e (w+1) h := by
  cases e
  · exact (test_no (p:=ret true) h₀ (ret_spec false _ _)).weaken le_rfl (by omega)
  · exact (test_yes (q:=ret false) h₀ (ret_spec true _ _)).weaken le_rfl (by omega)

variable [DecidableEq I] [Fintype I] {α : Type}

def collect (f : I → Flow A A α) : List I → (I → α) → Flow A A (I → α)
  | [],v => ret v
  | i::l,v => (f i).bind fun a =>
    (note (.addr i) ()).bind fun _ => collect f l (Function.update v i a)

theorem collect_list {f : I → Flow A A α} {v : I → α}
    (hf : ∀ i, Holds (f i) t x x (v i) w h) (l : List I) (y : I → α)
    (hy : ∀ i ∉ l, y i = v i) :
    Holds (collect f l y) t x x v (l.length*(w+1)) h := by
  induction l generalizing y with
  | nil =>
    rw [show y=v by funext i; exact hy i (by simp)]
    exact (ret_spec _ _ _).weaken (Nat.zero_le _) (Nat.zero_le _)
  | cons i l ih =>
    have hs : Meets ((Code.addr i : Code A _).run t x) i 1 0 := ⟨rfl,le_rfl,le_rfl⟩
    have hu := ih (Function.update y i (v i)) (by
      intro j hj
      by_cases he : j = i
      · simp [he]
      · rw [Function.update_of_ne he,hy _ (by simp [he,hj])])
    rw [collect,List.length_cons,Nat.succ_mul]
    exact ((hf i).bind (f:=fun a => (note (.addr i) ()).bind
      (fun _ => collect f l (Function.update y i a)))
      ((note_spec hs ()).bind (f:=fun _ => collect f l (Function.update y i (v i))) hu)).weaken
      (by omega) (by omega)

theorem collect_ok {f : I → Flow A A α} {v : I → α}
    (hf : ∀ i, Holds (f i) t x x (v i) w h) (y : I → α) :
    Holds (collect f Finset.univ.toList y) t x x v (Fintype.card I*(w+1)) h := by
  simpa only [Finset.length_toList,Finset.card_univ] using
    collect_list hf Finset.univ.toList y (by simp)
end Rank2.Keys
