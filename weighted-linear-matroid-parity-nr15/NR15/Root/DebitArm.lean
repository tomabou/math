import NR15.Root.DebitDay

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

variable {G₀ : Finset I} {e₀ : I → ℕ} {o₀ : Mem ℕ} {k₁ : I}
    {W : Sequence I F} {r₁ : Mem ℕ} {L₀ : Grid F}

variable (a₀ : Received K owner f ρ G₀ R V X D v η x p J w L k₀ n y z₀ M i j a v₀)
    (c₀ : Fabric X D x w v L B line (tonesAt χ price))

local notation "tokens" => Sheet.sequence x w v η L
include a₀

def sourceTax (x : Sheet F) (j : ℕ) := if j ∈ x.lead then 1 else 0

theorem Received.source :
    z₀.free + z₀.lead.card + sourceTax x j ≤ y.free + y.lead.card := by
  obtain ⟨_,_,_,_,_,_,s,_⟩ := a₀.item
  rcases s.site.arm.arm with g|g
  · have v := (s.site.soon g).2.2
    have l : y.link i < y.link j := s.site.mark.symm ▸ s.site.low
    have t := (s.site.advance.test.distinct s.site.hub_not v l.ne).2.labels
    rw [sourceTax,ite_eq_left g]
    omega
  have u := (s.site.advance.test.feed s.site.prior.done).labels
  rw [sourceTax,ite_eq_right (show j ∉ x.lead from fun v =>
    (s.site.issued.good.1.separate _ g.2).2.2 (s.site.issued.good.2.leaders_iff.mp v).1)]
  omega

include c₀
theorem Received.ink (u : v₀.2.2 = true) :
    j ∈ x.lead ∧ y.ink j = χ k₀ := by
  obtain ⟨_,_,_,_,_,_,s,_,_,_,_,_,r⟩ := a₀.item
  obtain ⟨w,h⟩ := s.site.color ((entry_mark s.site r).2.symm.trans u)
  have t := c₀.ready.paint.single _ s.site.candidate k₀
    (by rw [s.tag.root];simp [axis])
  have a := ((c₀.ribbon false).bound _
    (mem_union_left D (c₀.ready.grows.ext.sub (s.site.issued.good.2.leaders_iff.mp w).1))).2
  rw [tones,inherit_old (c₀.ready.issued.old s.site.candidate)] at a
  have e : (names B j).2.1 = x.ink j :=
    ((c₀.ribbon false).ink _ (c₀.ready.grows.ext.sub
      (s.site.issued.good.2.leaders_iff.mp w).1)).trans
      (c₀.ready.grows.ext.mono _ (s.site.issued.good.2.leaders_iff.mp w).1)
  exact ⟨w,h.trans (e.symm.trans (congrArg Prod.fst (a.trans t.symm)))⟩

theorem Received.exception (l : p ∈ x.named) (β : Bool) :
    fund X z₀ p β + (v₀.2.2 && decide (χ k₀ = β)).toNat ≤ fund X y p β := by
  obtain ⟨_,_,_,_,_,_,s,_,_,d,r,_,t⟩ := a₀.item
  have v := s.site.charge_fixed d l r β
  rw [← (entry_mark s.site t).2] at v
  cases h : v₀.2.2 with
  | false => rw [h] at v;exact v
  | true => rw [h,(a₀.ink c₀ h).2] at v; exact v

theorem Received.black (l : p ∈ x.named)
    (d : v₀.2.2 = false → keep (measure B v₀ j).1 = false) :
    z₀.account + z₀.lights (chosen keep a M) + fund X z₀ p true + 2 * reserved x j ≤
      y.account + fund X y p true := by
  obtain ⟨_,P,_,H,_,rfl,s,_,rfl,r,b,c,t⟩ := a₀.item
  have g := s.site.charge_fixed r l b true
  have h := s.site.fee c (tip_signal s.site) (tip_reads s.site j)
    (by rw [tip_first s.site]; exact one_ne_zero)
  have p : z₀.lights (chosen keep P.length M) ≤
      z₀.lights (sideLog X y z₀ i j (trigger y z₀ j) M) := by
    rw [sideLog]
    split
    · exact choose_lights ..
    next q =>
      have z := d ((entry_mark s.site t).2.trans (Bool.eq_false_iff.mpr q))
      have m := marker s.site
        (fun _ u => (c₀.known _ (s.rest.ext.sub u)).trans (s.rest.ext.tagged _ u))
        (focus c₀.listed) t
      obtain ⟨P',e,Q,f,p',u,_⟩ := m.witness
      rw [p'] at z
      obtain ⟨r,b,c⟩ := u _ (tip_reads s.site j) (tip_signal s.site)
      rw [tip_first s.site] at b
      exact skip_black f z r (b.trans_ne one_ne_zero) c
  unfold exceptionCost at h
  omega

end NR15.Root.Loom
