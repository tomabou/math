import FastLDMI.Tier.Pending
import FastLDMI.Maintain.Finish

/-! # Expired branches and the inverse fans at their heads -/


open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Tier
open Polar Bundle Arbor Motion
noncomputable section

variable {V U K : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
  {P : Book V K} {Y : Bin V K} {C D : V → Prop} {h i j : V}
  {M A N : Polar.Change V K} {e : U → V} {k : U} {q : V → ℤ}
  {x y : Store V K} {u θ : ℤ} {d : Decision V K} {f : V → K}


omit [Fintype V] in
theorem Stored.no_packet {w : Twig V K} (g : Stored P Y C h q M w) :
    packet w = none := by
  cases g with
  | point => rfl
  | pair => rfl
  | fork z _ | held z _ => simp [packet,z.positive.ne']

def internal (x : Store V K) : Matrix V V K :=
  Matrix.of fun i j =>
    if x.m i = x.m j then
      match below x i with
      | some (y,_) => decoded y.toBed i j
      | none => 0
    else 0

def recovered (x : Store V K) (M : Polar.Change V K) :=
  slide (-internal x) * basis (undo x).forward * M


namespace Pending
variable (p : Pending P Y x M θ)
include p
omit [Fintype V]

theorem undo_ok : (undo x).Coherent := p.fixed

theorem closed (a : below x i = none) :
    Front P Y (fun j => x.m j = x.m i) (x.m i) x.q M (x.nodes (x.m i)) θ := by
  unfold below at a
  generalize e : x.nodes (x.m i) = w at a ⊢
  have h := p.parts _ (p.fixed i)
  rw [e] at h
  cases h with
  | closed t => exact t
  | expired => simp [packet] at a

theorem opened (a : below x i = some (y,f)) :
    ∃ A, Cache P Y (fun j => x.m j = x.m i) y A ∧ f (x.m i) = 1 ∧
      (∀ j, x.m j = x.m i → f j ≠ 0 → x.q (x.m i) ≤ x.q j) ∧
      (∀ j, x.m j = x.m i → x.q j = y.q j) ∧
      FuseOn (fun j => x.m j = x.m i) (x.m i) f y.B M A ∧
      Clear Y (fun j => x.m j = x.m i) y θ := by
  unfold below at a
  generalize e : x.nodes (x.m i) = w at a
  have h := p.parts _ (p.fixed i)
  rw [e] at h
  cases h with
  | closed t => rw [t.1.no_packet] at a; contradiction
  | @expired g b N t c u z k r =>
    simp only [packet] at a
    obtain ⟨rfl,rfl⟩ := a
    exact ⟨N,t,u,z,k,r,c⟩

theorem same (i : V) : x.m (scatter x i) = x.m i := by
  rw [scatter]
  cases a : below x i with
  | none => exact p.fixed _
  | some v =>
    obtain ⟨y,f⟩ := v
    obtain ⟨_,u,_⟩ := p.opened a
    exact u.internal (i := i) rfl

theorem apart (d : x.m i ≠ x.m j) : scatter x i ≠ scatter x j :=
  fun t => d (by rw [← p.same i,t,p.same])

theorem fixed_out (i : V) : scatter x (scatter x i) = scatter x i := by
  unfold scatter
  change (match below x (scatter x i) with
    | some (w,_) => w.m (scatter x i)
    | none => x.m (scatter x i)) = scatter x i
  rw [below_eq (p.same i)]
  cases a : below x i with
  | none => exact p.same i |>.trans (by simp [scatter,a])
  | some v =>
    obtain ⟨y,f⟩ := v
    obtain ⟨_,u,_⟩ := p.opened a
    simp [scatter,a,u.fixed i rfl]


theorem allowed : Respects x.q x.q (undo x).back := by
  intro i j n
  by_cases g : i = j
  · rw [g]
  have v : x.m j = i := by
    by_contra k; exact n (by simp [Decision.back,Decision.mix,undo,g,k])
  have z : (undo x).row j ≠ 0 := by
    intro t
    exact n (by simp [Decision.back,Decision.mix,g,Decision.rate,t])
  cases a : below x j with
  | none => exact (z (by simp [undo,a])).elim
  | some w =>
    obtain ⟨y,f⟩ := w
    obtain ⟨_,_,_,b,_⟩ := p.opened a
    rw [← v]
    exact b _ rfl (by simpa [undo,a] using z)



end Pending

end
end FastLDMI.Tier
