import Rank2.Register.Register

/-! Compose the query and the original-coordinate insertion program. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.History
open Matrix Transfer Pencil Reach Run Polynomial Forest
variable {m k d w b h n r i j : ℕ} {K : Type} [Field K] {S P : Area m}
open Internal (Mid Cost Low)
variable {g : Gauge K} {N : ℕ} {B : Mid m K} {D : EntryTable m 2 K} {I J : Type}
    {R : Matrix (Line m) J K} {t : Handle m} {a a' a'' : Shelf m k}
    {Y : Archive k} {u : Fin d → K}
variable {l l' l'' : Log m K} {v : Shelf.Cache k N K}
    {f : Square.Routine d (slots k) 2} {L : ℕ[X]} {D₀ ε r₀ : ℝ}
open Code
variable [DecidableEq K] {o : Wish m} {q : List (Wish m)}

abbrev Work (d m k N : ℕ) := Both (Source d m k N) (Shelf.Output k N)
def showEq (d m k N : ℕ) : Code (Work d m k N) (Layout.Submit m (slots k)) :=
  .pair (.seq .snd .snd) (.seq .fst .snd)
def together (d m k N : ℕ) : Code (Both (Work d m k N) (File m)) (Source d m k N) :=
  .pair (.pair (.seq .fst (.seq .fst (.seq .fst .fst))) (.seq .fst (.seq .snd .fst))) .snd

def enroll (d N : ℕ) (_a : Shelf m k) (_o : Wish m) (c : Cover m) (y : Shelf.Result m k) :
    Flow (Work d m k N) (Label d m k N) :=
  let p := y.table.publish y.route y.handle c
  relay (p.withData (showEq d m k N) fun _ => together d m k N) (fun j => (y.shelf,j))

def register (N : ℕ) (f : Square.Routine d (slots k) 2) (a : Shelf m k) (o : Wish m) (c : Cover m) :
    Flow (Source d m k N) (Label d m k N) :=
  (Flow.after .fst (a.ask o.origin o.extra f N)).retain.bind (enroll d N a o c)

theorem enroll_ok {y : Shelf.Result m k} {z : Shelf.Output k N K} (hd : 0 < D₀)
    (hl : Ledger g b B D a (n+1) l) (hw : a.Well n o.origin)
    (hx : Shelf.Done g h b B D a o.origin o.extra D₀ ε y z r₀) :
    Pays g (enroll d N a o l.page y) (load u B D v l,z)
      (fun a' z' r => Applied g h b u B D a l n [o] D₀ ε a' z' (r₀+r)) (Flat.tax m b) := by
  obtain ⟨Y,hp,rfl⟩ := hx.post
  obtain ⟨l',he,hp'⟩ := Layout.publish_ok hx.report hx.small hl.sound (a.child o.origin o.extra)
  let W := 92*slots k+(58*m+2)*(l.left-l'.left)
  have ht : Meets ((showEq d m k N).run (height g) (load u B D v l,z)) (z.2,l.file) 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hr : Meets ((together d m k N).run (height g) ((load u B D v l,z),l'.file))
      (load u B D z.1 l') 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hc := (hp'.withData (g:=fun _ => together d m k N) ht hr).weaken
    (show 0+W+0 ≤ W by omega) (show max (max 0 (Flat.tax m b)) 0 ≤ Flat.tax m b by omega)
  unfold enroll
  rw [hx.table,hx.handle]
  exact Pays.relay (f:=fun j => (y.shelf,j)) hc
    ⟨z.1,l',rfl,rfl,hx.synced,add_change hl hw hd hp he⟩

theorem register_ok (hf : Square.Certified f D₀ ε L)
    (ha : a.Valid) (hv : Shelf.Synced g h B D a v)
    (hu : Stage.Alphabet g h u) (hh : 2 ≤ h) (hb : Small g h B) (hd : Small g h D)
    (hl : Ledger g b B D a (n+1) l) (hL : L.eval (h+d+slots k) ≤ b)
    (ho : o.Legal a n) (hn : n ≤ k^2+1) (hc : a.size ≤ N) :
    Pays g (register N f a o l.page) (load u B D v l)
      (Applied g h b u B D a l n [o] D₀ ε) (priceH m h b) := by
  have hr : Shelf.Ready a o.origin o.extra := ⟨ha,ho.1.mono hn,ho.2⟩
  have he := Shelf.ask_ok hf hr hv hc hh hb hd hu
  have hp : Meets ((.fst : Code (Source d m k N) (Shelf.Input d m k N)).run (height g)
      (load u B D v l)) ((u,B,D),v) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have ht := Flat.ticket m b
  apply ((he.pre hp).retain.weaken (show max h (L.eval (h+d+slots k)) ≤ priceH m h b
    by unfold priceH;omega)).bind_same
  rintro y ⟨x,z⟩ r ⟨hx,hz⟩
  dsimp only at hx hz
  subst x
  exact (enroll_ok hf.1 hl ho.1 (y:=y) (z:=z) (r₀:=r)
    ⟨hz.post,hz.synced,hz.report,fun i => (hz.small _).trans hL,hz.table,hz.handle⟩).weaken (le_max_right ..)

end Rank2.Local.History
