import Teste44

/-! Exact check for 240 ≤ s < 265. -/
namespace D44.Cert
set_option maxRecDepth 60000
set_option maxHeartbeats 40000000

private theorem line_240 : line 240 = true := by decide +kernel
private theorem line_241 : line 241 = true := by decide +kernel
private theorem line_242 : line 242 = true := by decide +kernel
private theorem line_243 : line 243 = true := by decide +kernel
private theorem line_244 : line 244 = true := by decide +kernel
private theorem line_245 : line 245 = true := by decide +kernel
private theorem line_246 : line 246 = true := by decide +kernel
private theorem line_247 : line 247 = true := by decide +kernel
private theorem line_248 : line 248 = true := by decide +kernel
private theorem line_249 : line 249 = true := by decide +kernel
private theorem line_250 : line 250 = true := by decide +kernel
private theorem line_251 : line 251 = true := by decide +kernel
private theorem line_252 : line 252 = true := by decide +kernel
private theorem line_253 : line 253 = true := by decide +kernel
private theorem line_254 : line 254 = true := by decide +kernel
private theorem line_255 : line 255 = true := by decide +kernel
private theorem line_256 : line 256 = true := by decide +kernel
private theorem line_257 : line 257 = true := by decide +kernel
private theorem line_258 : line 258 = true := by decide +kernel
private theorem line_259 : line 259 = true := by decide +kernel
private theorem line_260 : line 260 = true := by decide +kernel
private theorem line_261 : line 261 = true := by decide +kernel
private theorem line_262 : line 262 = true := by decide +kernel
private theorem line_263 : line 263 = true := by decide +kernel
private theorem line_264 : line 264 = true := by decide +kernel

theorem up_265 (h : below line 240 = true) : below line 265 = true := by
  have h := more 240 h line_240
  have h := more 241 h line_241
  have h := more 242 h line_242
  have h := more 243 h line_243
  have h := more 244 h line_244
  have h := more 245 h line_245
  have h := more 246 h line_246
  have h := more 247 h line_247
  have h := more 248 h line_248
  have h := more 249 h line_249
  have h := more 250 h line_250
  have h := more 251 h line_251
  have h := more 252 h line_252
  have h := more 253 h line_253
  have h := more 254 h line_254
  have h := more 255 h line_255
  have h := more 256 h line_256
  have h := more 257 h line_257
  have h := more 258 h line_258
  have h := more 259 h line_259
  have h := more 260 h line_260
  have h := more 261 h line_261
  have h := more 262 h line_262
  have h := more 263 h line_263
  have h := more 264 h line_264
  exact h

end D44.Cert
