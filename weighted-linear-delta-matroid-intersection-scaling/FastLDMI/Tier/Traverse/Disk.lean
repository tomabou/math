import FastLDMI.Tier.Traverse.State

/-!
# Lifting an ordinary snapshot or a previously held frame

The runtime tag distinguishes the two cases. Each proof below works for
every local book and change of coordinates satisfying the input predicate.
-/

open Matrix Finset LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Traverse
open Polar Arbor Unroll Inventory Pulse
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {P P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {i j h : V} {l : ℤ} {f : V → K} {B : Bed V K} {c : V → Twig V K}
  {a b p q : ℕ}

variable {x y : State V K} {t : Policy} {z : View V K}
  {r : Axis V} {D : Disk V K} {v : Batch.Frame V K} {s : Entry V K}

def direct (Y : Bin V K) (h : V) (f : V → K) (B : Bed V K)
    (c : V → Twig V K) : View V K := ⟨h,f,⟨B,c⟩,Y,none⟩

def saved (v : Batch.Frame V K) : View V K :=
  ⟨v.disk.initial,v.disk.row,v.disk.low,v.under,some v⟩

inductive ReadAt (x : State V K) (h : V) (l : ℤ) : View V K → Prop
  | ordinary {f B c} (tag : x.nodes h = .fork l f B c)
      (mark : ¬Pinned x.bank (x.part h) h) :
      ReadAt x h l (direct x.bank h f B c)
  | packet {f B c D} (tag : x.nodes h = .fork l f B c)
      (mark : Pinned x.bank (x.part h) h) (disk : x.bank.read h = some D) :
      ReadAt x h l (saved ⟨D,some f,x.bank.under h,l⟩)

inductive Link (P : Book V K) (M : Polar.Change V K) (x : State V K)
    (h : V) (l : ℤ) : View V K → Prop
  | ordinary {f B c N}
      (branch : Tier.Branch P (x.part h) h x.q M l f B N)
      (kids : Cache P x.bank (x.part h) ⟨B,c⟩ N) :
      Link P M x h l (direct x.bank h f B c)
  | packet {P₀ A N D f}
      (file : File P P₀ (x.bank.under h) (x.part h) h x.q M l (D.commit h f) A N) :
      Link P M x h l (saved ⟨D,some f,x.bank.under h,l⟩)

omit [Fintype V] in
theorem ReadAt.link (w : ReadAt x h l z)
    (u : Stored P x.bank (x.part h) h x.q M (x.nodes h)) : Link P M x h l z := by
  cases w with
  | ordinary tag mark =>
    obtain ⟨_,p,q⟩ := u.regular tag mark
    exact .ordinary p q
  | packet tag mark disk =>
    obtain ⟨D,P₀,A,N,p,q⟩ := u.separate tag mark
    rw [p.entry] at disk
    cases Option.some.inj disk
    exact .packet (p.file q)

omit [Fintype V] in
theorem Link.old (w : Link P M x h l z) :
    ∃ P₀ A N u k, Tier.Branch P₀ (x.part h) z.origin u A k z.row z.below.toBed N ∧
      Cache P₀ z.inner (x.part h) z.below N := by
  cases w with
  | ordinary a b => exact ⟨_,_,_,_,_,a,b⟩
  | packet a => exact ⟨_,_,_,_,_,a.old,a.children⟩

def withdraw (x : State V K) (h : V) (z : View V K) : ℕ × ℕ :=
  match z.frame with
  | none => (0,0)
  | some v => (1+width (x.part h) v.disk,(size (x.part h))^2)

omit [Field K] in
theorem ReadAt.redeem (w : ReadAt x h l z)
    (g : x.m h = h) (u : Account p x.bank (x.part h) a b) :
    ∃ i j, Account p z.inner (x.part h) i j ∧
      a = i+(withdraw x h z).1 ∧ b = j+(withdraw x h z).2 := by
  cases w with
  | ordinary => exact ⟨a,b,u,rfl,rfl⟩
  | @packet f B c D tag mark disk =>
    obtain ⟨_,i,j,s,e,r⟩ := u.redeem g mark disk
    exact ⟨i,j,s,e.trans (Nat.add_assoc ..),r⟩

def recover (x : State V K) (h : V) (u : Payload V K) : Pulse (View V K) := do
  let p ← snd u
  let f ← fst p
  let B ← Batch.readPayload u
  let Y ← ref x.bank
  let h' ← ref h
  let n ← ref (none : Option (Batch.Frame V K))
  ref ⟨h',f,B,Y,n⟩

def earlier (v : Batch.Frame V K) : Pulse (View V K) := do
  let D ← ref v.disk
  let h ← ref D.initial
  let f ← ref D.row
  let B ← ref D.low
  let Y ← ref v.under
  let a ← Batch.putSome v
  ref ⟨h,f,B,Y,a⟩

def load (r : Axis V) (x : State V K) (h : V) (u : Payload V K) : Pulse (View V K) := do
  let g ← ref x.m
  let Y ← ref x.bank
  let d ← Batch.detect r g h Y
  test d (fun _ => do
    let v ← Batch.reuse Y h u
    Pulse.cases v (fun _ => recover x h u) earlier)
    (fun _ => recover x h u)

omit [Fintype V] [Field K] in
theorem load_time (r : Axis V) (x : State V K) (h : V) (u : Payload V K) :
    (load r x h u).time ≤ 96 + r.len*37 := by
  have p := Batch.detect_time r x.m h x.bank
  have q := Batch.reuse_time x.bank h u
  simp only [load,bind_time,ref_time,ref_val,test_time,cases_time]
  split
  · split <;> simp only [recover,earlier,Batch.readPayload,Batch.putSome,bind_time,
      ref_time,fst,snd] <;> omega
  simp only [recover,Batch.readPayload,bind_time,ref_time,fst,snd]
  omega

theorem load_correct (r : Axis V) (a₀ : Valid t x a b) (u : Pick t x h l f B c) :
    ReadAt x h l (load r x h (l,f,B,c)).val := by
  have d := Batch.detect_correct r x.m h x.bank
  change (Batch.detect r x.m h x.bank).val ↔ Pinned x.bank (x.part h) h at d
  simp only [load,bind_val,ref_val,test_val]
  split
  next m =>
    have mark := d.mp m
    obtain ⟨P,M,p⟩ := a₀.stored u.fixed
    obtain ⟨D,P₀,A,N,q,_⟩ := p.separate u.tag mark
    rw [Batch.reuse_val q.entry]
    exact .packet u.tag mark q.entry
  next mark => exact .ordinary u.tag (mt d.mpr mark)

end
end FastLDMI.Tier.Traverse
