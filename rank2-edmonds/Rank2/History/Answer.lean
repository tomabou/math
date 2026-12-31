import Rank2.History.Query

/-! A complete attempt, including the actual write into the saved
point array. The returned weights remain available for insertion. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.History
open Matrix Transfer Pencil Reach Run Polynomial Forest
variable {m k d w b h n r i j : ℕ} {K : Type} [Field K] {S P : Area m}
namespace Shelf
variable {a a' a'' : Shelf m k} {t : Handle m} {c : Cell m k} {Y : Archive k}
open Internal (Mid Cost Low)
variable {g : Gauge K} {N : ℕ} {B : Mid m K} {D : EntryTable m 2 K}
open Code
variable [DecidableEq K] {v : Cache k N K} {z : Values k K} {u : Fin d → K} {A₀ : Wire}
variable {f : Square.Routine d (slots k) 2} {L : ℕ[X]} {D₀ ε : ℝ} {F : Flat (slots k) K}

abbrev Output (k N : ℕ) := Both (Cache k N) (Flat.Weights (slots k))
abbrev Tmp (d m k N : ℕ) := Both (Input d m k N) (Square.Answer (slots k) 2)

/-- The two extra labels pass the already constructed table and the
new handle on to publication. -/
structure Result (m k : ℕ) where
  shelf : Shelf m k
  route : Route (slots k)
  table : Layout m (slots k)
  handle : Handle m

def saveCode (i : Option ℕ) (d m k N : ℕ) : Code (Tmp d m k N) (Output k N) :=
  let H : Code (Tmp d m k N) (Cache k N) := .seq .fst .snd
  .pair (match i with
    | none => H
    | some r => .write H (.addr (pos N r)) (.seq .snd .fst)) (.seq .snd .snd)

theorem save_ok (i : Option ℕ) (e : Source d m K) (v : Cache k N K)
    (x : Values k K) (u : Flat.Weights (slots k) K) :
    Meets ((saveCode i d m k N).run (height g) ((e,v),x,u)) (update i v x,u) 2 0 := by
  cases i
  · exact ⟨rfl,Nat.zero_le _,le_rfl⟩
  · exact ⟨rfl,le_rfl,le_rfl⟩

def askWithin (a : Shelf m k) (t : Handle m) (S : Area m) (f : Square.Routine d (slots k) 2) (N : ℕ) :
    Flow (Input d m k N) (fun _ : Result m k => Output k N) :=
  (takeFlow (a.dispatch t S d N)).bind fun r =>
    (Flow.after (a.fetch t r.1 d N) (Square.run f (a.old t).mem)).retain.bind fun l =>
      (takeFlow (Meter.renew a t l.1)).bind fun f =>
        (takeFlow (Meter.issue a t r.1 r.2)).bind fun u =>
          Flow.send ⟨Meter.updated a t r.1 r.2 l.1 f,l.2,r.1,u⟩
            (saveCode (Meter.target a t f) d m k N)

/-- The cache has cells numbered 0 through N. Keep the same limits on
metadata writes, even in unreachable control branches. -/
def addressable (a : Shelf m k) (t : Handle m) (N : ℕ) :=
  a.size ≤ N ∧ t.key ≤ N ∧ a.home t ≤ N

instance (a : Shelf m k) (t : Handle m) (N : ℕ) : Decidable (a.addressable t N) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def ask (a : Shelf m k) (t : Handle m) (S : Area m) (f : Square.Routine d (slots k) 2) (N : ℕ) :
    Flow (Input d m k N) (fun _ : Result m k => Output k N) :=
  if a.addressable t N then a.askWithin t S f N else Flow.fail

def effort (a : Shelf m k) (t : Handle m) (Y : Archive k) (D ε : ℝ) :=
  (readW k:ℝ) + (1 + Station.charge D ε (a.old t).mem Y) + 2

structure Done (g : Gauge K) (h b : ℕ) (B : Mid m K) (D : EntryTable m 2 K)
    (a : Shelf m k) (t : Handle m) (S : Area m) (D₀ ε : ℝ)
    (l : Result m k) (y : Output k N K) (r : ℝ) : Prop where
  post : ∃ Y, Posted a l.shelf t (a.child t S) S Y ∧ r = a.effort t Y D₀ ε
  synced : Synced g h B D l.shelf y.1
  report : Layout.Reported (a.proposed t S) B D ⟨l.route,y.2⟩
  small : ∀ i, height g (y.2 i) ≤ b
  table : l.table = a.proposed t S
  handle : l.handle = a.child t S

theorem ask_ok (hf : Square.Certified f D₀ ε L) (hr : a.Ready t S)
    (hv : Synced g h B D a v) (hn : a.size ≤ N)
    (hh : 2 ≤ h) (hb : Small g h B) (hd : Small g h D) (hu : Stage.Alphabet g h u) :
    Pays g (a.ask t S f N) ((u,B,D),v)
      (Done g h (L.eval (h+d+slots k)) B D a t S D₀ ε) (max h (L.eval (h+d+slots k))) := by
  have haddr : a.addressable t N := ⟨hn,hr.ok.key.le.trans hn,hr.before.le.trans hn⟩
  rw [ask,ite_eq_left haddr]
  have hp := dispatch_ok (N:=N) hr g ((u,B,D),v)
  have hpre := Pays.take (P:=fun r y w => r = (a.proposed t S,piece t S) ∧
    y = ((u,B,D),v) ∧ w = (Layout.Seat.fee (slots k) (strip k):ℝ)) hp ⟨rfl,rfl,rfl⟩
  apply (hpre.weaken (Nat.zero_le _)).bind_same
  rintro _ _ _ ⟨rfl,rfl,rfl⟩
  obtain ⟨hc,hb',hd',hx⟩ := fetch_ok hr hv hh hb hd u
  have hy := hf.pays hu hb' hd' hx
  have hz := (hy.after hc).retain
  apply hz.bind_same
  rintro ⟨Y,r⟩ ⟨x,⟨y,v'⟩,p⟩ c ⟨he,_,⟨hF,hh'⟩,ht⟩
  simp only at he
  subst x
  let current : Tmp d m k N K := (((u,B,D),v),(y,v'),p)
  have hd := Meter.renew_ok g (W:=Tmp d m k N) current a t Y
  have hpaid := Pays.take (P:=fun i z s => i = Meter.selected a t Y ∧
    z = current ∧ s = (Meter.cost k:ℝ)) hd ⟨rfl,rfl,rfl⟩
  apply (hpaid.weaken (Nat.zero_le _)).bind_same
  rintro _ _ _ ⟨rfl,rfl,rfl⟩
  have hi := Meter.issue_ok g (W:=Tmp d m k N) current a t S
  have ht' := Pays.take (P:=fun j z s => j = a.child t S ∧
    z = current ∧ s = (Meter.issueW k:ℝ)) hi ⟨rfl,rfl,rfl⟩
  apply (ht'.weaken (Nat.zero_le _)).bind_same
  rintro _ _ _ ⟨rfl,rfl,rfl⟩
  dsimp only
  rw [Meter.updated_eq,Meter.target_eq]
  refine Pays.send (V:=fun _ : Result m k => Output k N) (i:=⟨a.post t S Y,r,a.proposed t S,a.child t S⟩) ((save_ok (g:=g) (a.whereTo t Y) (u,B,D) v (y,v') p).weaken le_rfl
    (Nat.zero_le _)) ?_
  refine ⟨⟨Y,hr.posted hF.progress,?_⟩,hv.next hr hn (Square.parked.mpr hF.kept),
    ⟨hF.valid,hF.exact⟩,hF.height,rfl,rfl⟩
  rw [ht,hh']; unfold effort readW; push_cast; ring

end Shelf
end Rank2.Local.History
