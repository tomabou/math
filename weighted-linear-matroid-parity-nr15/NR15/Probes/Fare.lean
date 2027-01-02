import NR15.Probes.Trials

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP


open NR53 NR15.Run NR15.DP Finset Run.Flow Atlas
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z S W P : Type}
  {R V G H : Finset ℕ} {A : Columns F} {K ρ fee ε : ℝ} {B d n k j i : ℕ}
  {chan : Channel F Z} {z : Z} {z₀ z₁ : Z × Hub F} {r r₀ r₁ : Reply F}
  {sens : Sensor F X} {conf : Source.Params} {m : Msg F} {l : List (Msg F)}
open Line
variable {M : Model R V A} {D : Level M} {J : Zone D X}
  {box : Station D Z Y} {p q : Atlas R V A}
namespace Wire

variable {g : UnitGear F S} {a : UnitGear F X} {b : UnitGear F Y} {v : X → S}
  {sys : Net F S g} {s₀ : X}
  {st : Act X (Msg F)}

open Batch (Mode Kernel Driver Params Marks Page channel params delay waitMax markStep pageStep
  marked filled Plan pageGear)
open Pass (UnitA UnitB Feed Cabinet)
variable {core : Kernel F P} {driver : Driver P} {clk : Mode}
  {slack : 0 < ε} {front : Front.State F X} {table : Back.Index F}

variable {marks tips : Mem ℕ} {T : Caps} {u : Pack F X P}
open WP.Front (Book Fit Sync minId)
variable {w : Stock M marks tips} {e : Installed J sens tips}
variable {y : Y}
open Pass (entitled reserveHot loadCost score privateFee)
variable {span cost₀ cost₁ : Widths}
variable {C : Columns F} {vecs : Mem (Vector F)} {o : Atlas R V A} {ledger : Log F}
local notation "sys₀" => net sens core d slack u B K ρ
variable {t : Test} {xs ys : Schedule} {root : ℕ} {ys₀ : Y} {f : Caps → ℕ}


def allowance (D : Level M) (G : Finset ℕ) (s : Log F) :=
  ∑ i ∈ G \ s.used, 3*D.fee i
def tokenFee (D : Level M) (s : Log F) (i : ℕ) :=
  if Log.Fresh D s i then 3*D.fee i else 0

theorem pay_one (v : i ∈ G) (D : Level M) (vecs : Mem (Vector F)) (ledger : Log F) :
    allowance D G (ledger.push D (entry D vecs i)) + tokenFee D ledger i ≤ allowance D G ledger := by
  unfold tokenFee Log.push
  change (∑ j ∈ G \ (if Log.Fresh D ledger i then
    (⟨insert i ledger.used,store ledger.data i (vecs i)⟩ : Log F) else ledger).used, 3*D.fee j) +
    (if Log.Fresh D ledger i then 3*D.fee i else 0) ≤ _
  split
  next h =>
    unfold allowance
    rw [← sum_erase_add _ _ (mem_sdiff.mpr ⟨v,h.2⟩)]
    exact Nat.add_le_add_right (sum_le_sum_of_subset fun j r => by
      obtain ⟨a,b⟩ := mem_sdiff.mp r
      simp only [mem_insert,not_or] at b
      exact mem_erase.mpr ⟨b.1,mem_sdiff.mpr ⟨a,b.2⟩⟩) _
  exact le_refl _

theorem pay_both (a : i ∈ G) (b : j ∈ G) (c : i ≠ j)
    (D : Level M) (vecs : Mem (Vector F)) (ledger : Log F) :
    allowance D G (ledger.send D (entry D vecs i) (entry D vecs j)) +
    Line.fare D ledger i j ≤ allowance D G ledger := by
  have x := pay_one a D vecs ledger
  have y := pay_one b D vecs (ledger.push D (entry D vecs i))
  have h : Log.Fresh D (ledger.push D (entry D vecs i)) j ↔ Log.Fresh D ledger j := by
    simp [Log.Fresh,Log.pushed,entry,ticket,Level.token,c.symm]
  unfold tokenFee at x y
  unfold Line.fare firstPay bonus Log.send
  simp only [h] at y
  split_ifs at x y ⊢ <;> first | omega | (rename_i u; exact False.elim (by tauto))

structure Grant (D : Level M) (G : Finset ℕ) (q : Atlas R V A) (T : Caps) : Prop where
  patron : M.bank q T
  paid : ∀ i ∈ G, M.charged T i
  white : ∀ i ∈ G, M.allow q T (D.key i)
  black : ∀ i ∈ G, M.ink i = true → M.sufficient q T (D.key i)

theorem Grant.entry (v : Grant D G q T) (a : i ∈ G) :
    Granted D q T (Wire.entry D vecs i) := ⟨fun _ => v.paid _ a,fun _ => v.black _ a⟩

theorem Grant.test (v : Grant D G q T) (h : Trial R G C t) :
    FailPass D q T (Wire.entry D vecs t.2.1) (Wire.entry D vecs t.2.2) :=
  ⟨⟨v.entry h.one,v.entry h.two⟩,v.white _ h.one⟩

def assetsAt (box : Station D Z Y) (p q : Atlas R V A) (G : Finset ℕ)
    (T : Caps) (y : Y) (n : ℕ) :=
  box.budget p q T y + allowance D G (box.log y) + n*(32*M.scale)

end Wire
end NR15.WP
