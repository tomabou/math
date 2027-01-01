import WLMI.ThreadBits.ReaderBatch
import WLMI.ThreadBits.ReaderEmit

/-! # Composition of the five readers at an internal node -/
noncomputable section
namespace WLMI.ThreadBits.Readers
open WLMI.Model WLMI.Flow
open WLMI.PivotBits.TraceCheck (plain cat fork)
open WLMI.Twin (tree Value Link Program pair vec stack opt same)
variable {K U V P X Y Z Q : Type} [Field K] [DecidableEq K] {C : Machine K}
    {ε ρ j n t u h b : ℕ}
    {I : Link U U} {D : U → Prop} {J : Link X X} {S : X → Prop}
    {H : Link Y Y} {A : Y → Prop} {W : Link Z Z} {B : Z → Prop}
    {G : Link V V} {E : Link Q Q} {F : Q → Prop} {T : Link P P} {R : P → Prop}

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable [DecidableEq V]
    {o : Port K U P V Q ε ρ} {site : Site K U V ε} {i : V}
    {ci : Build K (fun _ : U => i) 10} {m : Batch.Press K U V Q (2*b) ρ}
    {up down : Line K U V ε h}

theorem line (L : Laws C) (hu : Piped C j I D G up) (hd : Piped C j I D G down)
    (hs : Place C I G site) (ho : Access C j I D T R G E F o)
    (hm : Device C j I D G E F m) (hi : Fixed C I G ci) (d : ℕ) :
    Piped C j I D G (WLMI.Flow.line up down site o m ci d) := by
  intro X J S p hp
  have ht : Place C I G o.site := ⟨ho.twin.choose,ho.site⟩
  obtain ⟨a,z,ha⟩ := hu hp
  obtain ⟨c,w,hc⟩ := hm.reader ht L ha.paid hi (h+1) d
  obtain ⟨f,v,hf⟩ := ho.emit L hc.paid
  obtain ⟨g,x,hg⟩ := gate hs hi hf.paid D h (2*b)
  obtain ⟨r,y,hr⟩ := hd hg.paid
  apply Open.cap
  exact ⟨r,y,ha.chain (hc.chain (hf.chain (hg.chain hr)))⟩

end WLMI.ThreadBits.Readers
end
