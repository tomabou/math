import NR15.Run.Route

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Run
open NR53
variable {F X Y Z : Type} [Field F] [DecidableEq F] {I : Type*}
  {x x' : X} {y : Y} {z : Z} {c d b t : ℝ} {k n : ℕ}


namespace Flow
variable {S : Type} {B i j a m : ℕ}
  {xs ys zs ws : List X} {buf arr : Mem X}
  {s u v : S} {z : X}


open Pipe
variable {p : Motion S X} {r : Work S X} {K A ρ : ℝ}
  {l L w : List (Mem X)} {seat : Seat S X} {δ : ℝ}

variable {ok : S → Prop} {pad : Mem X}

variable {q : Tick S X Y} {pr : Print S X Y} {ds : List Y}

variable {f : X → Bool} {need : S → Bool} {blank : X} {nilY : Y}

variable {p₀ : Act S X}

variable {cmd : Command S X Y} {env : Setting S X Y} {d₀ : Mem S}
  {tag : X → Bool}

theorem pad_finish (h : 0 < B) (a : tag z = false) (v : ∀ x ∈ xs, tag x = true) :
    ∃ m j, m*B < xs.length+B ∧ Finish tag B m (xs ++ List.replicate j z) z := by
  obtain ⟨m,b,c,d⟩ := ceil_packet h xs.length
  refine ⟨m,m*B+1-xs.length,c,?_,?_,?_,?_,a⟩
  · simp;omega
  · simp [Nat.succ_mul];omega
  · intro i r t e
    rw [List.getElem?_append_left (d i r)] at e
    exact v _ (List.mem_of_getElem? e)
  rw [List.getElem?_append_right b,List.getElem?_replicate]
  simp only [ite_eq_left (show m*B - xs.length < m*B+1-xs.length by omega)]

def finalFee (n m B : ℕ) (K ρ : ℝ) :=
  (m:ℝ)*(n*K+reserve B ρ) + n*reserve B ρ + 1

theorem Route.terminal (h : Route cmd pr need f blank nilY K ρ B d₀ n xs i)
    (g : Engine p₀ cmd pr need f blank nilY env n B K ρ) (o : env.ok (d₀ n))
    (w : Play p₀ f (d₀ n) xs [] u j) (a : p₀ u none z u 0)
    (b : ∀ x, f x = false → tag x = true) (v : tag z = false)
    (c : i+j ≤ m*B) (k₀ : 1 ≤ t) (k₁ : ((n+1:ℕ):ℝ) ≤ t)
    (k₂ : finalFee (n+1) (m+1) B K ρ ≤ t) :
    Executes (delivery cmd pr need f nilY) tag
      ((B,n+1,m+1),starting d₀,blank) z t := by
  obtain ⟨l,q,h₀,z₀⟩ := h.network
  obtain ⟨w₁,t₁,y,p₁,l₁,e₁⟩ := w.expand g.none.1 l h₀
  have good : ∀ x ∈ y, tag x = true := by
    intro x x₀
    apply b
    by_contra! z₂
    have u := List.mem_filter.mpr ⟨x₀,Bool.eq_true_of_not_eq_false z₂⟩
    simp [l₁] at u
  obtain ⟨r,j₀,z₁,y₀⟩ := pad_finish g.pos v good
  have kn := le_trans (Nat.cast_nonneg _) g.base
  have rn : r ≤ m := by
    by_contra! e
    have l := Nat.mul_le_mul_right B e
    rw [Nat.succ_mul] at l;omega
  have endTape := p₁.append (repeat_out a j₀)
  rw [List.append_nil] at endTape
  refine ⟨k₀,k₁,b _ g.none.1,g.pos,_,r,K,ρ,kn,
    .step (q.take w₁) g.station.safe ⟨o,Nat.zero_le _⟩
      endTape,y₀,Nat.succ_le_succ rn,?_⟩
  have rp : 0 ≤ reserve B ρ :=
    mul_nonneg (by positivity) g.fee
  simp only [finalFee,Nat.cast_add,Nat.cast_one] at k₂ ⊢
  exact le_trans (add_le_add_left (add_le_add_left
    (mul_le_mul_of_nonneg_right
      (show (r:ℝ)+1 ≤ (m:ℝ)+1 by exact_mod_cast Nat.succ_le_succ rn)
      (by positivity)) _) _) k₂

end Flow

end NR15.Run
