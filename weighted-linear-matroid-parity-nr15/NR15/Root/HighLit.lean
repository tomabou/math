import NR15.Root.HighLights

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Glow
open NR53.Phys NR53.Skew NR53.Front NR53.Wedge
variable {F U H : Type} [Field F] [DecidableEq F] {n p r e v : ℕ} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {d : Gap (Fin n)}
  {z : Depot F} {s : Search.Labels} {a : Mem ℕ}
  {L : Prices r e} {A : Mat F r p} {w : Fin p → ℤ} {B : Selection p} {S : Selection r}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {g : ↥S → Fin n} {G : Locations r e v} {u : Fin v → ℕ}
  {live : Mem Bool} {strength names : Mem ℕ}


variable {K : Type} {α : Halo (Fin n) K} {M : ℕ} {b : Mem ℕ}
variable (c : Chart A w B S L z R P f m g)
    (l : ∀ i : Fin r, live i.val = true ↔ i ∈ S)
    (e : Dim α R (evalAt n z.1.1.2) M)
    (j : ∀ i : ↥S, α.level (tip m g i) + 2*b i.val.val = 2*M)
include c l e j

theorem allowed (i : Fin n) (h : ¬ f i) :
    evalAt n z.1.1.2 i + (intensity R f α (2*M) i - α.level i : ℕ) ≤
      evalAt n (increase z r live b).1.1.2 i := by
  have z₁ : i.val < z.1.1.1.1.1 := i.isLt.trans_eq c.length.symm
  have t : evalAt n (increase z r live b).1.1.2 i =
      evalAt n z.1.1.2 i + 2*(offers z r live b i.val : ℤ) := by
    simp only [evalAt,increase,Ordinary.raised,tab_in _ _ z₁,offers]
  rw [t]
  unfold intensity
  split
  next p =>
    obtain ⟨x,q⟩ := c.pins.all _ p
    have a : m (g x) = i := by
      rw [q]
      rcases R.cover i with k|⟨k,rfl⟩
      · exact absurd (k ▸ p) h
      exact ((c.aux.single _ p).only k (R.own _).symm).symm
    have u : offers z r live b i.val = b x.val.val := by
      rw [←a];exact c.extra l x
    have v := j x
    rw [tip,a] at v
    omega
  omega

theorem lit : Bright (e.boost f) (start (increase z r live b) M) := by
  apply bright (y:=start (increase z r live b) M) (R:=R) c.stack.root.data
  constructor
  · exact fun i j h => e.cluster i j h
  · intro i k h
    have p := e.pay i k h
    change (α.toll (2*M) i k ≤ _) at p
    have t := Halo.boost_toll (i:=i) (j:=k) e.matchD (e.higher (f:=f)) (2*M)
    have u := allowed c l j i (fun d => h (c.aux.gates.silent _ d k))
    have v := allowed c l j k (fun d =>
      h (by rw [D.form.entry,c.aux.gates.silent _ d _,neg_zero]))
    change (α.boost R.ofAxis e.matchD (intensity R f α (2*M))).toll (2*M) i k ≤
      evalAt n (increase z r live b).1.1.2 i + evalAt n (increase z r live b).1.1.2 k
    omega
  intro i h
  have t : f i := by by_contra d;exact h (c.aux.gates.offGate i d)
  change 2*M ≤ intensity R f α (2*M) i
  rw [intensity,Wedge.home,c.aux.head _ t,ite_eq_left t]

end Glow
end NR15.Root.High
