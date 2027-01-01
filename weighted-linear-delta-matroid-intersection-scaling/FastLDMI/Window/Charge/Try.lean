import FastLDMI.Window.Charge.Entry

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree DTree.Match Arms.Dag MM Blocking.Emit
noncomputable section

namespace Bill
variable {T V P Q K : Type} [Field K] [Fintype T] [Fintype V] [DecidableEq T] [DecidableEq V]
  [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q] {A : LDMI.Mat (Axes T V) K}
  {f : Access T V K} {m n κ : ℕ} {γ : Fin m → T} {δ : Fin n → V}
  {u : List T} {l w : List V} {r : ℕ}

variable [DecidableEq K]

private theorem attempt_charge {i j k s h m n : ℕ}
    (a : i ≤ 16*(m+1)^2) (b : j ≤ 16*(n+1)^2)
    (c : k ≤ (κ+1)*(800*(m+n+1)^2))
    (d : s ≤ 650000000*(m+n+1)^2)
    (e : h ≤ 45+25*(m+n)) :
    i+j+k+s+h+23 ≤ (κ+1)*(700000000*(m+n+1)^2) := by
  have w : i+j+s+h+23 + 800*(m+n+1)^2 ≤ 700000000*(m+n+1)^2 := by
    clear c; nlinarith [Nat.zero_le (m*n)]
  have y := enlarge w c
  omega

theorem try_ok (a : Function.Injective γ) (b : Function.Injective δ)
    (s : Reads f A κ) (t : Alt A) :
    Correct A (pool γ) (pool δ) (attempt γ δ f).value ∧
    (attempt γ δ f).cost ≤ (κ+1)*(700000000*(m+n+1)^2) := by
  let u := Index.numbers m
  let v := Index.numbers n
  let x := smallTable u.value v.value γ δ f
  let y := search x.value
  let z := unpack u.value v.value γ δ y.value
  obtain ⟨r,c⟩ := table u.value v.value γ δ s
  have z₀ : x.value = restricted A γ δ := r
  obtain ⟨r₁,c₁⟩ := search_ok x.value (by rw [z₀]; exact restricted_alt t γ δ)
  rw [z₀] at r₁
  have r' : HI.Correct (restricted A γ δ) y.value := by unfold y; rw [z₀];exact r₁
  obtain ⟨r₂,c₂⟩ := unpack_ok u.value v.value a b r'
  rw [Index.length,Index.length,Fintype.card_fin,Fintype.card_fin] at c c₂
  refine ⟨r₂,?_⟩
  change u.cost+v.cost+x.cost+y.cost+z.cost+23 ≤ _
  exact attempt_charge (Index.numbers_cost m) (Index.numbers_cost n) c c₁ c₂

theorem call_ok {u : List T} {v : List V}
    (a : u.Nodup) (b : v.Nodup) (s : Reads f A κ) (t : Alt A) :
    Correct A u.toFinset v.toFinset (named u v f).value ∧
    (named u v f).cost ≤ (κ+1)*(701000000*(u.length+v.length+1)^2) := by
  have p : Function.Injective (labels u).value := by
    rw [(labels_ok u).1]; exact List.nodup_iff_injective_get.mp a
  have q : Function.Injective (labels v).value := by
    rw [(labels_ok v).1]; exact List.nodup_iff_injective_get.mp b
  obtain ⟨x,y⟩ := try_ok p q s t
  rw [pool_eq,pool_eq] at x
  refine ⟨x,?_⟩
  change (labels u).cost+(labels v).cost+(attempt (labels u).value (labels v).value f).cost+
    11 ≤ _
  rw [(labels_ok u).2,(labels_ok v).2]
  have z : (15+15*u.length)+(15+15*v.length)+11+700000000*(u.length+v.length+1)^2 ≤
      701000000*(u.length+v.length+1)^2 := by
    clear y; nlinarith [Nat.zero_le (u.length*v.length)]
  have t := enlarge z y
  omega

end Bill

end
end FastLDMI.Gliding
