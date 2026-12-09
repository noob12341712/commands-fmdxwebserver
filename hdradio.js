/*
 * HD Radio plugin descriptor for FM-DX Webserver.
 * Copy this file AND the hdradio/ folder into the webserver's plugins/ folder,
 * then enable "HD Radio" in Setup -> Plugins.
 */
var pluginConfig = {
    name: 'HD Radio',
    version: '1.4',
    author: 'hd_server companion',
    frontEndPath: 'hdradio/hdradio.js'
};

// Do not modify below this line.
// Exported both as the object itself and as { pluginConfig } so either loader style works.
if (typeof module !== 'undefined') {
    module.exports = Object.assign({}, pluginConfig, { pluginConfig: pluginConfig });
}
