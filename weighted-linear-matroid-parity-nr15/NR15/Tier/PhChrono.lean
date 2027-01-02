import NR15.Tier.PgSettle
import NR15.Tier.PeFrame
import NR15.Tier.NcCompute
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir
open Contacts Finset
open NR53.Branched Rescan.Period Rescan.Period.Partition Phys Wedge Wedge.Recover
open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested
open Matrix Skew
open scoped Classical
variable {n : ℕ} {F : Type} [Field F] [DecidableEq F]
  {α : Structure (Fin n)}
  {π f σ : Fin n → ℤ} {root pin ρ : Fin n → Fin n}
  {s : Fin n → Bool} {r : Bool}
  {P : FamilyOut F (Fin n)}
  {A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)}
  {A : Form F (Fin n → F)} {i j : Fin n}

namespace Fast
variable {u : Supply F} {k l t p : ℕ} {a b : Fin n}
  {w x y z : Fin u.1.2.1}

open NR53.Postorder Split.Pages Split.Pages.Compressed
open Phys.Bands
variable {c d : Fin k} {I : Type*} {T : I → ℝ}

variable {h : Plan n u} {g : Positive n u}
namespace Segments
variable {r₀ : Fin (ends u).1}


abbrev Hints := ℕ × Mem Replace.Directive

def hints (u : Supply F) : Hints := (u.1.2.1,u.1.2.2.1.2)

def chronicle (s : Hints) : ℕ → Mem ℤ :=
  scan (fun _ => 0) fun i b => store b (i+1) (b i + (s.2 i).2.2.2.1)

def clock (s : Hints) := chronicle s s.1

def stampAt (u : Supply F) (t : ℕ) := clock (hints u) t

theorem stable (s : Hints) (t p : ℕ) (b : t ≤ p) :
    chronicle s p t = chronicle s t t := by
  induction p,b using Nat.le_induction with
  | base => rfl
  | succ k a ih =>
    change store (chronicle s k) (k+1) _ t = _
    rw [store_other _ _ (by omega),ih]

theorem tick (v : t < u.1.2.1) :
    stampAt u (t+1) = stampAt u t + time u t := by
  unfold stampAt clock
  rw [stable (hints u) (t+1) _ (show t+1 ≤ (hints u).1 from v),stable (hints u) t _ (show t ≤ (hints u).1 from v.le)]
  change store _ (t+1) _ (t+1) = _
  rw [store_same]
  rfl

theorem monotone (g : Positive n u) (v : p ≤ u.1.2.1) (a : t < p) :
    stampAt u t < stampAt u p := by
  induction p with
  | zero => omega
  | succ p ih =>
    have e := (g.valid p v).1
    rw [tick v]
    rcases (Nat.le_of_lt_succ a).eq_or_lt with rfl|a
    · omega
    have := ih (Nat.le_of_succ_le v) a
    omega

theorem ends_skin (u : Supply F) : ends (skin u) = ends u := by
  unfold ends stops edgeBits endsAt equalRows Split.Pages.rowBits
  dsimp only [carrier,skin,supply,Postorder.Job.count,Postorder.Job.width,Postorder.Job.flags]
  <;> rfl

def window (v : Hints × Ids) (c i t : ℕ) : Bool :=
  if t < prior v.2 c then false
  else if t ≤ v.2.2 c then (v.1.2 t).2.2.2.2 i else true

def firstAt (v : Hints × Ids) (c i : ℕ) : ℕ :=
  Bisect.boundary (window v c i) v.1.1

def enter (u : Supply F) (c i : ℕ) : ℕ := firstAt (hints u,ends u) c i

theorem window_rules (u : Supply F) (c i t : ℕ) :
    window (hints u,ends u) c i t = true ↔
      beginAt u c ≤ t ∧ (t ≤ finish u c → active u t i = true) := by
  change (if t < beginAt u c then false else if t ≤ finish u c then active u t i else true) = true ↔ _
  split_ifs <;> simp_all

theorem increasing (g : Positive n u) (v : u.1.1 = n) (c : Fin (ends u).1) (i : Fin n)
    (b : beginAt u c.val ≤ p) (e : p ≤ t) (z : t ≤ finish u c.val)
    (y : active u p i.val = true) : active u t i.val = true := by
  subst n
  exact (one_page (stamped g) c.isLt b e z).1 y

theorem entrance (g : Positive n u) (v : u.1.1 = n) (c : Fin (ends u).1) (i : Fin n) :
    let a := enter u c.val i.val
    beginAt u c.val ≤ a ∧ a ≤ finish u c.val+1 ∧
      ∀ t, beginAt u c.val ≤ t → t ≤ finish u c.val →
        (active u t i.val = true ↔ a ≤ t) := by
  let test := window (hints u,ends u) c.val i.val
  have e : ∃ a, test a = true :=
    ⟨finish u c.val+1,(window_rules ..).mpr ⟨(nonempty c).trans (Nat.le_succ _),by omega⟩⟩
  let a := Nat.find e
  have d : test a = true := Nat.find_spec e
  obtain ⟨l,b⟩ := (window_rules ..).mp d
  have r : a ≤ finish u c.val+1 :=
    Nat.find_min' e ((window_rules ..).mpr ⟨(nonempty c).trans (Nat.le_succ _),by omega⟩)
  have j (t) : test t = true ↔ a ≤ t := by
    refine ⟨Nat.find_min' e,fun f => (window_rules ..).mpr ⟨l.trans f,?_⟩⟩
    exact fun s => increasing g v c i l f s (b (f.trans s))
  have y : enter u c.val i.val = a := at_first (r.trans (limit c)) j
  rw [y]
  refine ⟨l,r,fun t h w => ?_⟩
  rw [←j]
  exact ⟨fun d => (window_rules ..).mpr ⟨h,fun _ => d⟩,fun d => ((window_rules ..).mp d).2 w⟩

end Segments
end Fast
end NR53.Recovery.Mid.Fir
