import FastLDMI.Blocking.Instance
import FastLDMI.Blocking.RenameRun
import FastLDMI.Blocking.DecodeRun

/-! A proper shell after compilation. The source is found by a linear
scan. A sparse sweep and replay produce the next physical packet. -/
namespace FastLDMI.Blocking.Regions
open LDMI HI Finset Frozen
noncomputable section

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
  {F : Frozen T I R K} {d : ℕ} {t : Finset T} {s : Finset I}
  {P : Finset (Finset (V T I R))} {C D H : Finset (V T I R)}
  {x y i j : V T I R} {a : R} {b : I}

variable [Field K] [DecidableEq K] [Fintype T] [Fintype I] [Fintype R] {M : Mat (Axes T I) K}
variable {u : Family T I R K}

open Layers

variable {U : Type} [DecidableEq U] [Fintype U] {B : Stock T I R K}
  {q : Layout T I R K U} {i' j' : U} {k : ℕ} {c : V T I R} {h : ℤ}

open Emit Emit.Dir
variable {ss bb : List (V T I R)} {m w : ℕ} {a₀ : Axis (V T I R)}
    {e : V T I R ≃ Fin w}

open MM
variable {q' : Layout T I R K (Deck.Addr m)} {l : LocalTable T I R K m}

def startAt (a : Deck.Addr m → Bool) : Result (Deck.Addr m) :=
  let w := Seq.all (m+m+1)
  let v := Seq.select (fun i => ⟨a i,1⟩) w.value
  match v.value with
  | [] => ⟨Deck.blank m,1+1+1+w.cost+2+v.cost+2+1⟩
  | i::_ => ⟨i,1+1+1+w.cost+2+v.cost+2+1⟩

theorem startAt_spec {o : Deck.Addr m} {a : Deck.Addr m → Bool}
    (p : ∀ i, a i = true ↔ i = o) :
    (startAt a).value = o ∧ (startAt a).cost ≤ 20+17*(m+m+1) := by
  obtain ⟨x,k⟩ := Seq.select_le (T:=1) (fun i => ⟨a i,1⟩)
    (List.finRange (m+m+1)) a (fun _ => rfl) (fun _ => le_rfl)
  rw [List.length_finRange] at k
  have h (i) : i ∈ (List.finRange (m+m+1)).filter a ↔ i = o := by
    simp [p]
  simp only [startAt,Seq.all_eq,x]
  cases e : (List.finRange (m+m+1)).filter a with
  | nil => exact False.elim (by simpa [e] using (h o).mpr rfl)
  | cons i L =>
    exact ⟨(h i).mp (e.symm ▸ List.mem_cons_self),by simp only; omega⟩

def sweep (e : V T I R ≃ Fin w) (l : LocalTable T I R K m) (k : ℕ) :=
  let s := l.info
  let i := startAt s.source
  let v := externalSolve e l.matrix l.rows s.mate s.price s.member s.words i.value k
  let p := certifyPacket s.mate s.exit s.out s.items v.value
  (⟨p.value,1+1+1+i.cost+6+9+v.cost+4+5+p.cost⟩ : Result (Packet T I R K))

def amount (d : ℕ) (P : Finset (Finset (V T I R))) (H : Finset (V T I R)) :=
  (d+1)*(H.card+1)+(increase P H).card

private theorem budget {s l k d f g n m a t i v q : ℕ}
    (r : n=m+m+1) (u : k ≤ d) (b : m ≤ 4*s)
    (c : l ≤ 18*((s+1)*(1+1)+i)) (hp : 64 ≤ f) (hg : g ≤ f)
    (z : a ≤ s) (x : t ≤ 20+17*n)
    (y : v ≤ 50100*((k+1)*(1+n)+l)*g+36*a) (j : q ≤ 30*((d+1)*(s+1))*f) :
    1+1+1+t+6+9+v+4+5+q ≤ 2300000*((d+1)*(s+1)+i)*f := by
  have le : (k+1)*(1+n)+l ≤ 45*((d+1)*(s+1)+i) := by nlinarith
  replace y := y.trans (show _ ≤ 50100*(45*((d+1)*(s+1)+i))*f+36*s from by gcongr)
  have t := Nat.mul_le_mul_left s hp
  simp only [mul_assoc,mul_add,add_mul,mul_one,one_mul] at y j ⊢
  omega

set_option maxRecDepth 5000 in
theorem sweep_spec (e : V T I R ≃ Fin w) (f : Focus M F d P H)
    (t : Truth M F d P u) (r : Ready F d P u B) (b : ExistsCut F H)
    (z : splits H a) (v : Filled F d P H B h x q' l) (p : Bottom F d H h) :
    let y := sweep e l (F.atCut d H).toNat
    Offers d (insert H P) (renew F d P u H a) (tip a) y.value ∧
    y.cost ≤ 2300000*amount d P H*fee m w := by
  let k := (F.atCut d H).toNat
  have hb := b.depth f.valid
  have le : k ≤ d := by unfold k; omega
  have eq : (k:ℤ) = F.atCut d H := by unfold k; omega
  let y := v.indexed.blueprint f t r p x
  let G := y.recordsOf
  obtain ⟨o,u,w₀,_⟩ := y.begins b z
  have c := y.capsule b z u w₀ eq
  have src (i) : l.info.source i = true ↔ i = o := by
    rw [v.contents]
    change Layout.terminal q' i = true ↔ _
    rw [← mem_singleton (a:=o) (b:=i),← u]
    exact Layout.terminal_iff
  have flag : l.info.member = mask G := by
    rw [v.contents]
    funext i
    rw [Bool.eq_iff_iff,mask,decide_eq_true_eq]
    exact v.indexed.member
  have align : l.matrix = G.A := v.entries.trans (v.indexed.expression f t r p x).symm
  have ls := v.rows
  rw [align] at ls
  obtain ⟨start,paid⟩ := startAt_spec src
  let W := externalSolve e G.A l.rows G.m G.g (mask G) (Layout.copy q') o k
  obtain ⟨rack,cost⟩ := externalSolve_spec e c.plane ls (y.fits o)
  have rp := v.indexed.replay t r c rack rfl
  obtain ⟨msg,price⟩ := c.certify_spec rack rp
  have bound := c.items rack
  rw [Inventory.length] at bound
  have ml := v.mass
  rw [spent,split_dais f b z,card_singleton] at ml
  have sf : Sparse.Step.fee (m+m+1)+Sparse.Step.fee w ≤ fee m w := by
    unfold fee priceAt; omega
  let Q := certifyPacket q'.mate q'.exitLabel (outlet F d P H B q') (Layout.items q') W.value
  have pr : Q.cost ≤ 30*((d+1)*(H.card+1))*fee m w :=
    price.trans (Nat.mul_le_mul_left _ ((Nat.le_add_right _ _).trans sf))
  have tar := budget (r:=show m+m+1=m+m+1 from rfl) le v.height ml (fee_ge m w) sf
    bound paid cost pr
  dsimp only [sweep]
  rw [start,flag,align,v.contents]
  rw [v.contents] at tar
  exact ⟨msg,tar⟩
end
end FastLDMI.Blocking.Regions
