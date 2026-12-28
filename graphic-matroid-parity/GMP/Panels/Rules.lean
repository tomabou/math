import GMP.Panels.Charged
import GMP.Panels.ShortPass

/-!
# From the individual physical search laws to an interruption protocol
-/

namespace GMP.Panels.Short

open GMP.Cost Dispatch Colors Stack

variable {S : Type} {n : ℕ} {B : Board (Fin n)} {D : Service S}
  {C : Catalog D.directory n} {L : Guide B} {H : Tools S}
  {M : Account S} {u : Front (Fin n)} {i j : Fin n} {s : S} {w : ℕ}

/-- For exact searches the ordinary comparison can be used unchanged. -/
def Exact (D : Service S) (B : Board (Fin n)) (C : Catalog D.directory n)
    (M : Account S) (u : Front (Fin n)) (i j : Fin n) (s : S) (w : ℕ) : Prop :=
  let z := Dispatch.probe D (s,keys B i j)
  Resolved D B u i j C z.1 ∧ Transit M s z.1.2.1 z.2 (6*w+27)

theorem Exact.even (h : Exact D B C M u i j s w)
    (acc : B.Accurate u) (req : u.Request i j) (same : B.level i = B.level j) :
    Decision M L u i j s (Short.even D (s,keys B i j)) (6*w+37) := by
  let z := Dispatch.probe D (s,keys B i j)
  have diff : (keys B i j).2.1 ≠ (keys B i j).2.2 :=
    fun e => req.2.2 (congrArg u.tint (Fin.ext e))
  obtain ⟨state,safe⟩ := orient_safe (L := L) (p := M.pending z.1.2.1) h.1 acc req same
  change (orient (i.val,z.1)).1.1 = z.1.2.1 at state
  simp only [Short.even,branch,Cost.eq,diff,decide_false,Bool.false_eq_true,ite_false,
    Cost.bind,frame]
  change Decision M L u i j s
    ((orient (i.val,z.1)).1,1+(z.2+(orient (i.val,z.1)).2+1)+1) _
  unfold Decision Charge
  dsimp only
  rw [state]
  refine ⟨h.2.pad ?_,safe⟩
  change _ ≤ z.2 + _
  have bound := orient_cost (i.val,z.1)
  omega

theorem even_unary (h : Light M u i i w D.directory B 0) (valid : M.valid s) :
    Decision M L u i i s (Short.even D (s,keys B i i)) (6*w+37) := by
  simp [Short.even,branch,Cost.eq,show (keys B i i).2.1 = (keys B i i).2.2 from rfl]
  exact (h.tryOne valid).extend rfl (by omega)

def account (C : Catalog D.directory n) (spare : S → ℕ) (pending : S → Issue → Prop)
    (u : Front (Fin n)) : Account S :=
  ⟨C.valid u,C.credit u,spare,pending⟩

structure Rules (D : Service S) (L : Guide B) (C : Catalog D.directory n) (H : Tools S) where
  levels : C.level = B.level
  spare : S → ℕ
  unresolved : S → Issue → Prop
  price : ℕ
  initial : ∀ u s, C.valid u s → spare s ≤ n
  discard : ∀ u s, C.valid u s → ∀ i, u.keep i = true →
    spare (D.directory.erase.run (s,C.level i,i.val)).1 ≤ spare s
  unite : ∀ u s, C.valid u s → ∀ i j, u.Request i j → C.level i = C.level j →
    spare (D.directory.merge.run (s,C.level i,(u.tint j).val,(u.tint i).val)).1 ≤ spare s
  exactPair : ∀ u s, C.valid u s → B.Accurate u → ∀ i j, B.Reach i j → u.Request i j →
    0 < B.level i → (B.level i-1)%2 = 0 →
    Exact D B C (account C spare unresolved u) u i j s price
  exactOne : ∀ u, B.Accurate u → ∀ i, L.ordinary i → u.keep i = true →
    0 < B.level i → (B.level i-1)%2 = 0 →
    Light (account C spare unresolved u) u i i price D.directory B 0
  query : ∀ u s, C.valid u s → B.Accurate u → ∀ i j, Ready L u i j → 0 < B.level i →
    (B.level i-1)%2 ≠ 0 →
      let M := account C spare unresolved u
      let z := H.kind.run (s,keys B i j)
      Charge M s z price ∧ Shape M L u i j price D.directory H z.1.2
  repair : ∀ u s, C.valid u s → ∀ t, unresolved s t → L.justified t →
    let z := H.repair.run (s,t)
    C.valid u z.1 ∧ spare z.1 < spare s ∧
    z.2 + C.credit u z.1 + (C.price+80) ≤ C.credit u s

variable (P : Rules D L C H)

theorem Rules.inspect (valid : C.valid u s) (acc : B.Accurate u) (ready : Ready L u i j)
    (pos : 0 < B.level i) :
    Decision (account C P.spare P.unresolved u) L u i j s
      (inspection D H (s,keys B i j)) (6*P.price+53) := by
  let M := account C P.spare P.unresolved u
  have fit : M.valid s := valid
  by_cases e : (keys B i j).1 % 2 = 0
  · have call : Decision M L u i j s (even D (s,keys B i j)) (6*P.price+37) := by
      cases ready with
      | pair reach req =>
        exact (P.exactPair u s valid acc i j reach req pos e).even acc req reach.level
      | one same ord keep =>
        subst j
        exact even_unary (P.exactOne u acc i ord keep pos e) fit
    simp only [inspection,Cost.mod,Cost.bind,branch,Cost.eq,e,decide_true,ite_true]
    exact call.extend rfl (by omega)
  · have call := odd_paid (q := D.directory) (H := H) acc ready.level
      (P.query u s valid acc i j ready pos e)
    simp only [inspection,Cost.mod,Cost.bind,branch,Cost.eq,e,decide_false,Bool.false_eq_true,
      ite_false]
    exact call.extend rfl (by omega)

def Rules.protocol : Protocol L C H (inspector D H) where
  levels := P.levels
  spare := P.spare
  unresolved := P.unresolved
  unit := 6*P.price+53
  initial := P.initial
  discard := P.discard
  unite := P.unite
  inspect := by
    intro u s valid acc i j ready pos
    obtain ⟨paid,plan,openIssues⟩ := P.inspect valid acc ready pos
    exact ⟨paid.valid,plan,paid.carry,openIssues,paid.spare,paid.paid⟩
  repair := P.repair

end GMP.Panels.Short
