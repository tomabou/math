import FastLDMI.TS2.Transfer.Neutral

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2.Transfer
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
set_option synthInstance.maxSize 1800
variable {V U G K : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype U] [DecidableEq U] [Fintype G] [DecidableEq G]
  {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
  {X : Info V K} {h b i j : V} {r f : V → K} {t D : Finset V} {l : ℤ}
  {y : Store V K} {g : V → G} {heads : Heads g} {s : Shelf heads K}
open Gauge Activation
variable (a : Packet P h b f) (u : Arbor.Forest P All y L)
    (d : Genuine.Open P All y.toBed L X) (z : Floor y.q (Gauge.pull L f) l)

def latest (y : Store V K) (L : Matrix V V K) (b : V) (f : V → K) (l : ℤ) :=
  Activation.expose y (prices y.q b l) (y.B + Gauge.spoke b (Gauge.pull L f))

include a u d z

theorem on_cover :
    Direct.Open (board u.toSurface d) (cover (admit P b f) (latest y L b f l).toBed L {h,b}) := by
  intro j
  refine ⟨?_,rfl⟩
  have m := (table u.toSurface d j).1
  have w : Singles P {h,b} := a.singles
  by_cases e : ∃ i : Part (name y.m) j, i.val ∈ ({h,b} : Finset V)
  · obtain ⟨i,e⟩ := e
    exact move (previous u.toSurface a.alt w j i e)
      ((a.ready u z).toSurface.terminal a.singles a.checked j i e) m
  let k : Part (name y.m) j → V := Subtype.val
  have ne (i) : k i ≠ b := fun p => e ⟨i,mem_insert_of_mem (mem_singleton.mpr p)⟩
  have t : (P.mat - Gauge.spoke b f).submatrix k k = P.mat.submatrix k k := by
    ext i j
    exact (sub_apply ..).trans (by rw [Gauge.apart _ (ne i) (ne j),sub_zero,submatrix_apply])
  have c : flipPrice (prices y.q b l) {h,b} ∘ k = y.q ∘ k := by
    ext i
    rw [Function.comp_apply,flipPrice,if_neg (fun m => e ⟨i,m⟩),prices,if_neg (ne i)]
    rfl
  change Genuine.Valid _ ((admit P b f).tile k (flipPrice (prices y.q b l) {h,b}) L) _
  change Genuine.Valid _ (P.tile k y.q L) _ at m
  simp only [Input.tile,admit,Activation.replace,t,c]
  exact m


end
end FastLDMI.TS2.Transfer
