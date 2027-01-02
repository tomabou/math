import NR15.Flag.PaleParcel
import NR15.Flag.PaleTranscribed
import NR15.Flag.PaleGateRead
import NR15.Flag.PaleTriplet
import NR15.Flag.PaleRecover
import NR15.Flag.WarmLegs
import NR15.Flag.WarmWage
import NR15.Flag.PublicDyad
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree NR15.Flag.Ordered
open NR15.Root NR53.Phys.Bands
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {m : ℕ}
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) (Fin m)}
  {k : H} {T : Set H} {i j : Fin N}
  {K : Type} {τ : Reprice.Task K N}
  {A : Matrix (Fin N) (Fin N) F} {f : (Fin m) → K} {pay : (Fin m) → ℤ}
  {Y : Publication F N (Fin m)}
  {x : Cabinet F} {g : ℕ}

variable {M : ℕ} {σ : Fin N → Fin M}
  {p' s' : Fin M → ℤ} {h' : Fin M → Pile F}
  {U' H' : Type} {D' : Skew.Family F (Fin M) U'} {R' : Hubs D' H'}
  {P' : H' → FamilyOut F (Fin M)}
  {m' : ℕ}
  {z' : Layer R' p' s' h' P'} {q' : z'.Tops → Tagged F (Fin M) (Fin m')}
  {k' : H'} {T' : Set H'} {i' j' : Fin M}
  {K' : Type} {τ' : Reprice.Task K' M}
  {A' : Matrix (Fin M) (Fin M) F} {f' : (Fin m') → K'} {pay' : (Fin m') → ℤ}
  {Y' : Publication F M (Fin m')}
  {y : Cabinet F} {g' : ℕ}


open NR15.Tier NR53.Packing Ordered.Pale
variable [DecidableEq F] {d : Ledger F N (Fin m)} {d' : Ledger F M (Fin m')}
  {P₀ P₁ : Fold.Panel F} {code code' : Epoch.Codes}
  {w : Log} {hit : Set (Fin N)}
  {a : Fold.Slot x} {a' : Fold.Slot y}
  (r : Profile P₀ x τ f) (r' : Profile P₁ y τ' f')
  (g₀ : Growing N x 0) (a₀ : Retained x y w σ hit)
  (t : Ridge.Lift r.sound r'.sound w σ a a')
  (legs : Legs x w σ P₀ P₁ code code')
  (calendar : Begins x A τ f pay s Y 0)
  {I : Ids} (L : Layout r.sound a I)
  {X X' : Slip.ArrayIn F}
  (bill : X.1 = (Slip.clear P₀,a.val,I))
  (bill' : X'.1 = (Slip.clear P₁,a'.val,Mix.applyIds w.1 I))
  (replay : ∀ i ∈ Fold.Body r.sound a \ Fold.Core r.sound a, X'.2.2.1 (σ i).val = X.2.2.1 i.val)
local notation "p₀" => (Profile.sound r)
local notation "p₁" => (Profile.sound r')
local notation "H₀" => (Fold.hub p₀ a)
local notation "H₁" => (Fold.hub p₁ a')
local notation "sat₀" => (Fold.Body p₀ a \ Fold.Core p₀ a)
local notation "sat₁" => (Fold.Body p₁ a' \ Fold.Core p₁ a')
namespace Ivory
open Ordered.Pale.Slip NR15.Run Numerical

variable {l : ℕ}

include r r' bill bill' L g₀ a₀ t legs calendar
theorem equal_query (h : l < total X.1) :
    query X'.1 l (Slip.head X'.1) = query X.1 l (Slip.head X.1) := by
  have h₀ : l/3 < X.1.2.2.1 := by unfold total at h;omega
  obtain ⟨i,m,_,_,_,_,_,_,_,c,_,d,_⟩ := listed r r' g₀ a₀ t legs calendar L bill bill' h₀
  obtain ⟨k,_,_,u,_⟩ := details r bill
  obtain ⟨k',_,_,u',_⟩ := details r' bill'
  by_cases e : l%3 = 0
  · simp only [query,e,ite_true,Slip.trialRow,d,c,k,k',u,u']
    exact (t.twin_main p₀ p₁ g₀ a₀ m _ _).2
  simp only [query,e,ite_false,u,u']
  simp [Probe.pairAt,Fold.edgeAt,emptyGrid]

include replay
theorem each (h : l < X.1.2.2.1) : Triplet w.1 X X' l := by
  obtain ⟨i,m,j,n,c,d,c',d',e,u,z,u',z'⟩ := listed r r' g₀ a₀ t legs calendar L bill bill' h
  obtain ⟨k,_,_,b,q⟩ := details r bill
  obtain ⟨k',_,_,b',q'⟩ := details r' bill'
  have o := t.twin_main p₀ p₁ g₀ a₀ m (emptyGrid F) (emptyGrid F)
  have p := t.twin_gate p₀ p₁ g₀ a₀ m (emptyGrid F) (emptyGrid F)
  have s := t.twin_gate p₀ p₁ g₀ a₀ n (emptyGrid F) (emptyGrid F)
  refine ⟨by rw [c',c,a₀.names i (t.survives p₀ p₁ g₀ a₀ (mem_sdiff.mp m).1)],
    by rw [d',d,a₀.names j (t.survives p₀ p₁ g₀ a₀ (mem_sdiff.mp n).1)],e,?_,?_,?_,?_,?_⟩
  · simp only [prices,Prod.mk.injEq,k,k',c,c',d,d',q,q']
    exact ⟨by rw [u,u',o.1],by rw [u,u',p.1],by rw [z,z',s.1]⟩
  · simp only [Slip.trialRow,b,b',u,u',k,k',c,c',p.2]
  · simp only [Slip.trialRow,b,b',z,z',k,k',d,d',s.2]
  · rw [c,c'];exact replay i m
  rw [d,d'];exact replay j n

theorem imitated (handle : X'.2.1 = X.2.1)
    (base : X'.2.2.2.1 = X.2.2.2.1) : Imitated w.1 X X' := by
  obtain ⟨k,i,j,_,q⟩ := details r bill
  obtain ⟨k',i',j',_,q'⟩ := details r' bill'
  refine ⟨handle,base,by rw [bill,bill'];rfl,?_,?_,
    fun _ => equal_query r r' g₀ a₀ t legs calendar L bill bill',
    fun _ => each r r' g₀ a₀ t legs calendar L bill bill' replay⟩
  · rw [low,low,q,q',j,j',k,k',t.pin]
    exact (t.bottom_wage p₀ p₁ g₀ a₀ (Fold.in_core.mpr
      (Fold.resident p₀ (Fold.wide (Fold.depth p₀ a) le_rfl)))).symm
  rw [q,q',i,i',k,k',t.pin]
  exact (t.top_wage p₀ p₁ g₀ a₀ (Fold.home p₀ a)).symm

end Ivory
end NR15.Flag.Aux
