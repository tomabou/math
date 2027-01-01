import FastLDMI.Global.Feed.Run

/-! # Composing two recursive processes with the actual transfer -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Feed
open Delivery Pulse
noncomputable section

variable {V W K α σ : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype W] [DecidableEq W] [DecidableEq K]
    {Y : Finset V} {i : V} {j : W} {v : Axis V}
    {T : MM.Seed} {β γ M R m n a d e L δ : ℕ}
    {s t : Stage V K} {l r z : Pack V K} {H : List Tag} {S : Finset ℕ}
variable {u w : Packet α V K} {p q b : Stream α V K}
    {f : Emitter α V K σ} {x y : σ} {D E : List (V → K)}
variable (cfg : Config T K v (Redo.slots 1) M 1 β γ R S) (menu : Menu S H)
    (ok : Suitable M R γ S l) (domain : Confined l Y)
    (bound : Y.card ≤ a) (limit : mass l ≤ a)
variable {g : Rec α V K σ} (ih : Sound β γ R S M a d e Y f g)
    (state : Trace f δ p x l y) (few : size p ≤ M^2) (fits : p.length ≤ 2^e)

include cfg menu ok domain bound limit ih state few fits in
theorem graft_ok (half : River.Halves p d (q,b)) :
    (graft T v M e H Y g q b x).Ensures (· = (l,y))
      (budget β γ R S M a (d+1) e p l + δ - (40+p.length*20)) ∧
    40+p.length*20 ≤ budget β γ R S M a (d+1) e p l + δ := by
  obtain ⟨j,pa,pb,qa,qb⟩ := half
  change q++b = p at j
  subst p
  obtain ⟨r,z,w,ca,cb,h,c₀,c,k⟩ := state.split
  subst l
  have l₀ := c.length
  have z₀ := k.length
  rw [forward_len] at z₀
  have hl : r.length ≤ 2^e := by rw [List.length_append] at fits; omega
  have hb : b.length ≤ 2^e := by rw [List.length_append] at fits; omega
  have l₁ : mass r ≤ a := by rw [mass_add] at limit; omega
  have l₂ : mass z ≤ a := by rw [mass_add] at limit; omega
  have f₁ : size q ≤ M^2 := by rw [size_add] at few; omega
  have f₂ : size b ≤ M^2 := by rw [size_add] at few; omega
  have d₁ : Confined r Y := fun _ p => domain _ (List.mem_append_left _ p)
  have d₂ : Confined z Y := fun _ p => domain _ (List.mem_append_right _ p)
  have r₁ := ih q x r w c pa qa (l₀ ▸ hl) f₁ (first ok) d₁ l₁
  have r₂ := ih (forward r b) w z y k (by rw [forward_len];exact pb)
    (by rw [forward_len]; exact qb) (by rw [forward_len];exact hb)
    (by rw [forward_size];exact f₂) (second ok) d₂ l₂
  have a₁ := transfer_ok cfg menu (first ok) d₁ bound l₁ hl f₂
  let u := budget β γ R S M a d e q r + ca
  let v' := budget β γ R S M a d e (forward r b) z + cb
  let A := takePrice β γ R S M a (size b) Y.card e r
  have k₀ : (graft T v M e H Y g q b x).Ensures (· = (r++z,y))
      (u+1+(2+1+(2+1+(A+(10+b.length*50+size b*38)+1+
        (v'+1+(2+1+(2+1+(3+r.length*12+1+4)))))))) := by
    unfold graft
    apply Pulse.fixed r₁.1 r₁.2
    apply after_time (n:=2) le_rfl
    apply after_time (n:=2) le_rfl
    apply Pulse.fixed a₁.1 a₁.2
    apply Pulse.fixed r₂.1 r₂.2
    apply after_time (n:=2) le_rfl
    apply after_time (n:=2) le_rfl
    apply Pulse.fixed (River.chain_val ..) (River.chain_time ..)
    exact ⟨rfl,le_rfl⟩
  have high : Y.card ≤ M^2 := by
    have z := cfg.small
    rw [Axis.length_eq] at z
    exact (Finset.card_le_univ _).trans z
  have j := charge (β:=β) (γ:=γ) (R:=R) (e:=e)
    (weight (S:=S) (a:=a) cfg.base high
      (show 0 < (r++z).length by
        rw [List.length_append,l₀];exact Nat.add_pos_left pa _)
      l₀ z₀ rfl)
  have b₀ := recursive β γ R S M a d e q b r z
  rw [List.length_append] at j ⊢
  unfold u v' A at k₀
  constructor
  · exact k₀.mono (by omega)
  omega

end
end FastLDMI.Global.Feed
