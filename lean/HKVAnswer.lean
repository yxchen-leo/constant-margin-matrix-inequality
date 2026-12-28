module

public import HKVBridge
public import HKV28.Conjecture28

@[expose] public section

/-!
Only the translation is new to this local audit. The proof of the general
coefficientwise inequality is from yukiiqwq245/Math, HKV.coefficientwise, commit da72eb5945121186f9d72424a25da563e4517c8f.
-/

theorem verified_MO198423 : OMA.S_mo_198423.Target :=
  TableTranslation.of_coeff HKV.coefficientwise
